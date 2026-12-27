"""Runs one part of the frozen confirm.py in its own process and clears unused GPU buffers every 20 updates.
The first run of confirm.py stopped in part B because those buffers filled the memory. The frozen files are unchanged: only the call that
draws a batch is wrapped, and it returns the same batch. Usage: resume.py B   or, on pilot seeds, resume.py test CLEAR"""
import sys

import torch

import confirm
import model

draw, count, peak = model.batch, [0], [0.]
CLEAR = int(sys.argv[2]) if len(sys.argv) > 2 else 20


def batch(*args):
    count[0] += 1
    if CLEAR and count[0] % CLEAR == 0:
        torch.mps.synchronize()
        torch.mps.empty_cache()
    peak[0] = max(peak[0], torch.mps.driver_allocated_memory()/2**30)
    return draw(*args)


model.batch = batch
if sys.argv[1] == "test":
    S = 24
    nets = [model.initial(range(99000, 99000+S), 128, 32) for _ in range(3)]
    p = {k: torch.cat([q[k] for q in nets]).to("mps") for k in nets[0]}
    for part in range(3):
        p = model.train(p, 60, 4000, size=256, seeds=S)[0]
        print("clear every", CLEAR, "| updates", 60*(part+1), "| peak GB", round(peak[0], 1), "| checksum", float(sum(q.cpu().double().sum() for q in p.values())), flush=True)
        peak[0] = 0.
else:
    confirm.run(sys.argv[1], confirm.HERE, confirm.PARTS[sys.argv[1]])
    print("peak GB", round(peak[0], 1))
