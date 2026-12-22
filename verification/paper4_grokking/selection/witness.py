"""One example from the paired study. Requires only PyTorch. No data files."""
from itertools import product
import torch
from torch import nn


def network(scale):
    torch.manual_seed(12096)
    net = nn.Sequential(nn.Linear(8, 64), nn.ReLU(), nn.Linear(64, 1))
    with torch.no_grad():
        net[0].weight.mul_(scale)
        net[0].bias.mul_(scale)
        net[2].weight.div_(scale)
    return net


def optimizer(net, scale):
    groups = []
    for parameters, s in [(list(net[0].parameters()), scale),
                          ([net[2].weight], 1/scale), ([net[2].bias], 1.)]:
        groups.append(dict(params=parameters, lr=.01*s, eps=1e-8/s, weight_decay=.1/s))
    return torch.optim.AdamW(groups, betas=(.9, .999))


def main():
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    x = torch.tensor(list(product((-1., 1.), repeat=8)))
    a = x[:, :2].prod(1)
    b = x[:, 2:6].prod(1)
    x[:, 2:6] *= 2.5
    train = a == b
    y = (a[train]+1)/2
    reference = network(1.)(x).detach()
    for adjust in (False, True):
        print("Compensated AdamW" if adjust else "Fixed AdamW")
        scores = []
        for scale in (1/8, 1., 8.):
            net = network(scale)
            torch.testing.assert_close(net(x), reference, rtol=0., atol=0.)
            opt = optimizer(net, scale if adjust else 1.)
            for _ in range(800):
                opt.zero_grad(set_to_none=True)
                loss = nn.functional.binary_cross_entropy_with_logits(net(x[train]).flatten(), y)
                loss.backward()
                opt.step()
            z = net(x).detach().flatten()
            scores.append(z)
            fit = int((z[train].sign() == a[train]).sum())
            agree = int((z[~train].sign() == a[~train]).sum())
            print(f"scale {scale:5g}   training {fit}/128   unseen following A {agree}/128")
        if adjust:
            for z in scores:
                torch.testing.assert_close(z, scores[1], rtol=0., atol=0.)


if __name__ == "__main__":
    main()
