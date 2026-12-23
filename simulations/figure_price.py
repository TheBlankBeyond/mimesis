"""Draws the figure of the paper on impact absorption. Run after impact_greedy.py."""
import os, re
from math import log, e
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
B = os.path.join(HERE, "..", "papers", "impact-absorption")
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
BLUE, ORANGE, GREY = "#2a5db0", "#c4600f", "#555555"
META = {"CreationDate": None}

def price():
    eps = 0.02
    rows = [l.split() for l in open(os.path.join(HERE, "reference", "impact_greedy.txt")).read().splitlines()[1:]]
    data = [(float(r[0]), float(r[1]), float(r[3])) for r in rows]
    R = np.geomspace(2, 130, 300)
    fig, ax = plt.subplots(figsize=(4.8, 3.0))
    ax.plot(R, 1 + np.log(R) / e - eps, color=BLUE, lw=2, label=r"$1+(\ln R)/e-\varepsilon$")
    ax.axhline(1 + log(4) - eps, color=ORANGE, lw=2, ls="--", label=r"$1+\ln\Gamma-\varepsilon$, $\Gamma=4$")
    g4 = [(r, v) for r, g, v in data if g == 4]
    ov = [(r, v) for r, g, v in data if g >= r and g != 4]
    ax.plot(*zip(*g4), "o", color=ORANGE, ms=6, label=r"computed, $\Gamma=4$")
    ax.plot(*zip(*ov), "s", color=BLUE, ms=6, label=r"computed, $\Gamma\geq R$")
    ax.set_xscale("log"); ax.set_xticks([2, 4, 10, 30, 100]); ax.set_xticklabels(["2", "4", "10", "30", "100"])
    ax.set_xlabel(r"mass ratio $R$"); ax.set_ylabel("price"); ax.legend(frameon=False, fontsize=8)
    fig.tight_layout(); fig.savefig(os.path.join(B, "figure-price.pdf"), metadata=META)

if __name__ == "__main__":
    price()
