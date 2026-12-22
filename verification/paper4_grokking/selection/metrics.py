"""Readout-aware and normalized versions of the pilot's entropy rank."""
import torch
from src.probes import rank


def representations(hidden, readout):
    h = hidden.double()
    h = h - h.mean(0)
    magnitude = h.norm(dim=0)
    weight = readout.double().norm(dim=0)
    safe = torch.where(magnitude > 0, magnitude, 1.)
    return {
        "raw": h,
        "standardized": h / safe,
        "weighted": h * weight,
        "contribution": h * (weight / safe).sqrt(),
    }


def ranks(hidden, readout):
    return {k: rank(x) for k, x in representations(hidden, readout).items()}
