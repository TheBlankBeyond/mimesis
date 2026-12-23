# Computational experiments

Plain Python 3 with numpy, scipy and matplotlib (`pip install -r requirements.txt`). The computations illustrate and test the theorems; they prove nothing.

| Script | Paper | What it does | Reference output |
|---|---|---|---|
| `learning_price.py N` (N = 0, 1, 2) | A, Table 1 | Monte Carlo of the growth of the completion time with ln R | `reference/learning_price.txt` |
| `drift_dynamic_programming.py N` (N = 0..5) | A, drift theorem | Optimum over all varying paces of the reduced system | `reference/drift_dynamic_programming.txt` |
| `drift_information.py` | A, drift theorem | Information formula by generalised least squares | `reference/drift_information.txt` |
| `impact_greedy.py` | B, Section 7 | Greedy march for monotone force laws | `reference/impact_greedy.txt` |
| `impact_threshold.py N` (N = 0..5) | B, Theorem 2 | Extremal law on refined grids | `reference/impact_threshold.txt` |
| `figure_self_consistency.py` | A | Draws Figure 1 | `../papers/price-of-learning/figure-self-consistency.pdf` |
| `figure_price.py` | B | Draws Figure 1 | `../papers/impact-absorption/figure-price.pdf` |

Each run takes about a minute or less per case on one core, except where noted by the script. Monte Carlo and grid results can differ slightly between library versions.
