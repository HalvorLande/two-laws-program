"""Shared-token MLP and one-block transformer for commutative addition."""
import torch
from torch import nn

P = 97


class Addition(nn.Module):
    def __init__(self, arch, width):
        super().__init__()
        self.arch = arch
        self.embed = nn.Embedding(P + 1, width)
        self.ff = nn.Sequential(nn.Linear(width, 4 * width), nn.ReLU(),
                                nn.Linear(4 * width, width))
        if arch == "transformer":
            self.attn = nn.MultiheadAttention(width, 4, batch_first=True)
            self.norm = nn.LayerNorm(width)
            self.final = nn.LayerNorm(width)
        elif arch != "mlp":
            raise ValueError(arch)
        else:
            self.ff = self.ff[:2]
        self.head = nn.Linear(width if arch == "transformer" else 4 * width, P)

    def hidden(self, x):
        a, b = self.embed(x).unbind(1)
        if self.arch == "mlp":
            return self.ff(a + b)
        # No position encoding. Only the final '=' query feeds the classifier.
        eq = self.embed.weight[P].expand_as(a)
        tokens = torch.stack((a, b, eq), dim=1)
        out, _ = self.attn(tokens[:, -1:], tokens, tokens, need_weights=False)
        h = self.norm(eq + out[:, 0])
        return self.final(h + self.ff(h))

    def forward(self, x):
        return self.head(self.hidden(x))
