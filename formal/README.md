# Lean development

Machine-checked parts of two papers:

* **Paper A**, *The price of learning under a safety limit* (library `PriceOfLearning`).
* **Paper B**, *Sharp limits of passive impact absorption when the mass is unknown* (library `ImpactAbsorption`).

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) and all dependencies
(`lake-manifest.json`) are pinned.

```sh
cd formal
lake exe cache get        # prebuilt Mathlib; without it Mathlib is compiled from source (hours)
lake build
lake env lean Audit.lean  # axioms of every theorem and lemma in both libraries
```

The audit fails if anything other than `propext`, `Classical.choice`, `Quot.sound` occurs. The last recorded
run is in `BUILD-REPORT.txt`.

## Labels

* **Fully formalized**: the Lean statement covers the paper statement; remaining differences are listed.
* **Discrete-time formalization**: proved from the model up, but in discrete time on a grid. The continuous-time
  statement of the paper is **not** formalized.
* **Conditional / partial**: a substantive step, or a statement under hypotheses the paper does not make.
* **Conventional proof only**: no Lean proof.

No statement about novelty or priority is formalized. The computations in the papers are not part of this project.

## Paper A

In the discrete-time results: levels are a grid of log-doses, types a grid of log-sizes; observations are
Bernoulli or Gaussian; controllers are causal, never lower the level, and are randomised only through a
**finite** random seed; the target is a fixed number `S >= 1` of levels; the sensor (and, for the sharp
results, the demand) vanishes below relative level 0.

| Paper statement | Label | Declarations | Differences from the paper |
|---|---|---|---|
| Monotone-kernel lemma | Fully formalized | `MonotoneKernel.monotone_kernel` | Finite interval `[a,b]` with the earlier mass lumped as `M0` at `a`; the half-line form follows by a one-line argument not in Lean. |
| "Alive or excluded" proposition | Fully formalized (integrable paces) | `MonotoneKernel.price_bound`, `price_on_set` | Paces with atoms or singular parts (pauses) are by hand. |
| Lower bound at every error level | Discrete-time formalization | `DiscreteLowerBound.lower_bound`, `change_of_measure`, `gauss_lower_bound`, `gauss_change`, `gauss_B` | Bernoulli sensor stands for the counting sensor, constant `p e^c`. Gaussian constant is `exp(-(sqrt L - sqrt c)^2)` (`c < L`), **not** the paper's `B_p(c) = Phi(Phi^-1(p) + sqrt(2c))`; same leading exponent only. |
| Sharp price `V / ln R -> kappa` | Discrete-time formalization | `CountingSharpPrice.sharp_upper`, `sharp_lower`; `GaussianSharpPrice.sharp_upper`, `sharp_lower` | Price of a fixed grid, `max_{s<S} min(k s, 1/J s)`, as `L = ln(1/p)` and range `M` grow. Demand must be nondecreasing (the paper allows any `k` and uses its running supremum). Sensor silent below level 0. Upper bound needs `M` known and large. |
| Grid constant tends to `kappa` | Conditional / partial | `GridLimit.tendsto_kstar`, `kappa_of_slack`, `kappa_of_crossing`, `grid_admissible`, `J0_eq` | A limit of constants only, taken after `L, M`; counting-sensor parametrisation; demand and rate continuous, nondecreasing, truncated below a smallest dose. No continuous-time controller or lower bound. |
| Passage from the two bounds to the limit | Conditional / partial | `PriceLimit.tendsto_A`, `liminf_bound`, `tendsto_price` | Both probabilistic bounds are hypotheses. Divergent information integral (`kappa = 0`) not covered. |
| One controller for all sizes (in probability) | Discrete-time formalization | `CountingAllSizes.all_sizes`, `minimax_all_sizes`; `GaussianAllSizes.all_sizes`, `minimax_all_sizes` | Controller knows `p` and `delta` (and `q`), not the size or range. Completion with probability `>= 1-q`, not in mean. |
| All sizes, mean completion time | Discrete-time formalization (counting only) | upper: `CountingMeanTime.mean_all_sizes`; lower: `DiscreteLowerBound.mean_time_bound` | No Gaussian mean-time result. Upper bound is `(kstar+delta) L (m+M0)`. Lower bound assumes every path finishes within the horizon. |
| Machine-checked discrete theorem (stated in the paper) | Fully formalized | `CountingAllSizes.minimax_all_sizes`, `GaussianAllSizes.minimax_all_sizes` | "Randomised" means a finite seed. |
| Consequences: exponents, worthless sensors, bias | Conventional proof only | none | |
| White noise and drift | Conditional / partial | `DriftInequality.differential_inequality_all`, `W_ge_one`; `DriftIntegrated.integrated_drift`, `integrated_drift_uniform`, `steady_state` | Only the verification inequality and its integration along absolutely continuous paths of the reduced system (reduced units, `kappa <= 1`). Filter, reduction from the noisy sensor, pauses, union bound and attainment are by hand. |
| Safety of likelihood-ratio exclusion | Discrete-time formalization | `SequentialExclusion.exclusion_safe`, `bernoulli_safe`, `gaussian_safe` | Every finite horizon; measurability in the history is not assumed. |

## Paper B

Common setting: stroke 1; a law `Phi >= 0` continuous on `[0,1] x (0,inf)` and locally Lipschitz in the squared
speed (`Admissible`) unless stated; a motion is a solution with positive squared speed; a body reaching zero
counts as stopped. The definitions exist twice with identical text for `Admissible` and `Motion`: namespace
`ImpactCore` (arrivals `[lam,1]`) and `ImpactGeneral` (general arrival sets).

| Paper statement | Label | Declarations | Differences from the paper |
|---|---|---|---|
| Orifice attains `I` | Fully formalized | `ImpactCore.attained`, `ImpactGeneral.attained` | |
| Exact price under energy overlap | Fully formalized | `ImpactGeneral.least_ratio_general`, `I_Icc`, `lower_bound_continuous`, `least_ratio_continuous`; `ImpactCore.least_ratio`, `least_ratio_interval` | Lean needs only `[a, R a/m]` to arrive for mass `m` (weaker than the paper). `eps < 1`; closed form needs `eps <= 1/e`. |
| Strict improvement without an interval `[a, Ra]` | Fully formalized | `ImpactGeneral.strict_improvement`, `overlap_dichotomy`, `overlap_dichotomy_continuous` | Masses `[1,R]`, `R > 1`, compact positive speed set, `eps <= 1/e`, as in the paper. |
| Unlimited mass: upper bound | Fully formalized | `ImpactCore.roof_attains` | Every ratio `1 + ln(1/lam) - e`, `0 < e < eps`. |
| Unlimited mass: cascade lower bound and rate | Fully formalized | `ImpactCore.cascade_bound`, `cascade_bound_simple`, `unlimited_mass_lower_bound`, `unlimited_mass_price`; `ImpactAbsorption.cascade_rate` | The Gamma distribution function is defined by iterated integrals (`ImpactCore.F`). Limit statements need `lam < 1`. |
| One exact stored bit | Fully formalized | `ImpactAbsorption.one_bit` | `eps <= 1`; the map from speed to state is an arbitrary function. |
| Drifting speed reading, `g >= 1/2` | Conditional / partial | `ImpactAbsorption.drifting_reading_bound`, `drifting_reading_exact`, `orifice_device`; `ImpactSwitching.drifting_reading_bound_measurable`, `drifting_reading_bound_random` | Controller = causal map from the reading (a function of position) to the command; arrival `u0 = 1`; `rho >= 0`. **Assumes** the closed loop of the heaviest body is solvable after any legitimate frozen prefix. Exactness is within the class with continuous commands; the measurable class has the lower bound only. Randomisation: finitely many seeds, guarantees for each. |
| Second bound at moderate `R` (two-phase) | Fully formalized | `ImpactCore.two_phase_bound` | Lean assumes `eps < exp(-T1/R)`; this follows by hand from `eps <= 1/e` and `Gamma < R`. |
| Consequence `rho* = 1 + ln Gamma - eps + O(ln^2 Gamma)` | Conventional proof only | none | |
| Noisy latch: limit as `R -> inf` | Fully formalized | `ImpactAbsorption.noisy_latch`, `noisy_latch_lower` | Lower bound needs `g > 0`. |
| Noisy latch: threshold at finite `R` | Fully formalized | `ImpactAbsorption.latch_helps`, `latch_useless` (periodic case: `ImpactGeneral.strict_improvement_periodic`) | Equality `2gK/(K-1) = ln R` is not covered. |
| Powered devices | Fully formalized | `ImpactCore.powered_bound`, `powered_bound_I`, `powered_no_gain` | `lam R <= 1`. The closed form `1 + ln R / e - eps'` is `powered_bound_I` combined with `I_Icc`; that combination is not a separate Lean theorem. |
| Drifting reading, small error: lower bound | Conditional / partial | `ImpactAbsorption.drifting_reading_small_error` | Same controller class and solvability assumption as above. |
| Drifting reading, small error: matching upper bound `V / ln R -> 2g e^(-2g)` | Conventional proof only | none | |
| Compact speed sets (mentioned in the verification section) | Fully formalized | `ImpactAbsorption.compact_speeds`, `interval_lower`, `finite_speeds` | |
