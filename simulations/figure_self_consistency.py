"""Draws the figure of the paper on the price of learning."""
import os, re
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
A = os.path.join(HERE, "..", "papers", "price-of-learning")
plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 9,
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42})
BLUE, ORANGE, GREY = "#2a5db0", "#c4600f", "#555555"
META = {"CreationDate": None}

def self_consistency():
    # U(s)=(1-s)+ with a Gaussian reading: K(s)=s, 1/J0(s)=4 nu^2 L / s^2
    c = 0.1
    s = np.linspace(0.2, 0.95, 300); k = c ** (1 / 3)
    fig, ax = plt.subplots(figsize=(4.6, 2.8))
    ax.plot(s, s, color=BLUE, lw=2, label=r"demand $K(s)$")
    ax.plot(s, c / s ** 2, color=ORANGE, lw=2, ls="--", label=r"$1/J_0(s)$")
    ax.plot([k], [k], "o", color=GREY, ms=7)
    ax.annotate(r"$\kappa=K(s_0)$", (k, k), (k + 0.05, k - 0.13), color=GREY)
    ax.set_xlabel(r"relative dose $s$"); ax.set_ylim(0, 1.5); ax.legend(frameon=False)
    fig.tight_layout(); fig.savefig(os.path.join(A, "figure-self-consistency.pdf"), metadata=META)

if __name__ == "__main__":
    self_consistency()
