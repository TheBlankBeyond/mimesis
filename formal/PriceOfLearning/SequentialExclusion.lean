import Mathlib

/-!
# Sequential exclusion with an adaptive design (discrete time)

A history is the list of past observations (newest first). The observation law under the truth and the likelihood
ratio may depend on the whole past, in particular through a control chosen from it. `reachProb` is the iterated
integral giving the probability of reaching a bad state within `n` further observations.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SequentialExclusion

variable {α : Type*} [MeasurableSpace α]

/-- Probability of ever reaching a `bad` state within `n` further observations.  The state is the
history together with the running ratio `v`. -/
noncomputable def reachProb (law : List α → Measure α) (ratio : List α → α → ℝ≥0∞)
    (bad : List α → ℝ≥0∞ → Prop) [∀ h v, Decidable (bad h v)] :
    ℕ → List α → ℝ≥0∞ → ℝ≥0∞
  | 0, h, v => if bad h v then 1 else 0
  | n + 1, h, v =>
    if bad h v then 1
    else ∫⁻ a, reachProb law ratio bad n (a :: h) (v * ratio h a) ∂(law h)

/-- **Ville with an adaptive design.**  If each one-step ratio has conditional mean at most `1`
under the truth, and a state is bad only when the running ratio is at least `c`, then the
probability of ever being bad is at most `v / c`. -/
theorem reachProb_le (law : List α → Measure α) (ratio : List α → α → ℝ≥0∞)
    (bad : List α → ℝ≥0∞ → Prop) [∀ h v, Decidable (bad h v)] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (hbad : ∀ h v, bad h v → c ≤ v)
    (hmean : ∀ h, ∫⁻ a, ratio h a ∂(law h) ≤ 1) :
    ∀ n h v, v ≠ ⊤ → (∀ h a, ratio h a ≠ ⊤) → reachProb law ratio bad n h v ≤ v * c⁻¹ := by
  have hone : ∀ h v, bad h v → (1:ℝ≥0∞) ≤ v * c⁻¹ := fun h v hb => by
    rw [← ENNReal.mul_inv_cancel hc0 hct]
    exact mul_le_mul_left (hbad h v hb) _
  intro n
  induction n with
  | zero =>
    intro h v _ _
    unfold reachProb
    split_ifs with hb
    · exact hone h v hb
    · exact zero_le
  | succ n ih =>
    intro h v hv hr
    unfold reachProb
    split_ifs with hb
    · exact hone h v hb
    · have hk : v * c⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hv (ENNReal.inv_ne_top.2 hc0)
      calc ∫⁻ a, reachProb law ratio bad n (a :: h) (v * ratio h a) ∂(law h)
          ≤ ∫⁻ a, (v * c⁻¹) * ratio h a ∂(law h) := by
            refine lintegral_mono (fun a => ?_)
            refine (ih (a :: h) _ (ENNReal.mul_ne_top hv (hr h a)) hr).trans (le_of_eq ?_)
            rw [mul_right_comm]
        _ = (v * c⁻¹) * ∫⁻ a, ratio h a ∂(law h) := lintegral_const_mul' _ _ hk
        _ ≤ v * c⁻¹ := mul_le_of_le_one_right' (hmean h)

/-- **Safety of the exclusion rule.**  Start with ratio `1`; the type is excluded only when the
running ratio is at least `1/p`.  Then the probability of ever excluding it (and hence of ever
violating a limit that the controller respects while the true type is not excluded) is at most
`p`, at every horizon, for every adaptive design. -/
theorem exclusion_safe (law : List α → Measure α) (ratio : List α → α → ℝ≥0∞)
    (bad : List α → ℝ≥0∞ → Prop) [∀ h v, Decidable (bad h v)] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hbad : ∀ h v, bad h v → p⁻¹ ≤ v)
    (hmean : ∀ h, ∫⁻ a, ratio h a ∂(law h) ≤ 1) (hr : ∀ h a, ratio h a ≠ ⊤) (n : ℕ) :
    reachProb law ratio bad n [] 1 ≤ p := by
  have := reachProb_le law ratio bad (c := p⁻¹) (ENNReal.inv_ne_zero.2 hpt)
    (ENNReal.inv_ne_top.2 hp0) hbad hmean n [] 1 ENNReal.one_ne_top hr
  simpa using this

/-! ## Bernoulli observations -/

/-- Success probability `t` (truth), `q` (tested type), `r` (reference), ordered `r ≤ q ≤ t`:
the one-step ratio has mean at most one. -/
theorem bernoulli_mean_le_one {t q r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hqt : q ≤ t)
    (hq0 : 0 < q) (hq1 : q < 1) : t * (r / q) + (1 - t) * ((1 - r) / (1 - q)) ≤ 1 := by
  have h1 : 0 < 1 - q := by linarith
  have e : 1 - (t * (r / q) + (1 - t) * ((1 - r) / (1 - q)))
      = (t - q) * (q - r) / (q * (1 - q)) := by
    have := hq0.ne'; have := h1.ne'
    field_simp; ring
  have : 0 ≤ (t - q) * (q - r) / (q * (1 - q)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hq0 h1).le
  linarith

/-- Bernoulli law with success probability `t`. -/
noncomputable def bern (t : ℝ) : Measure Bool :=
  ENNReal.ofReal t • Measure.dirac true + ENNReal.ofReal (1 - t) • Measure.dirac false

/-- **Adaptive Bernoulli safety.**  `t h`, `q h`, `r h` are the success probabilities after history
`h` under the truth, the tested type and the reference, all allowed to depend on the control. -/
theorem bernoulli_safe (t q r : List Bool → ℝ) (ht1 : ∀ h, t h ≤ 1) (hr : ∀ h, 0 ≤ r h)
    (hrq : ∀ h, r h ≤ q h) (hqt : ∀ h, q h ≤ t h) (hq0 : ∀ h, 0 < q h) (hq1 : ∀ h, q h < 1)
    (bad : List Bool → ℝ≥0∞ → Prop) [∀ h v, Decidable (bad h v)] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hbad : ∀ h v, bad h v → p⁻¹ ≤ v) (n : ℕ) :
    reachProb (fun h => bern (t h))
      (fun h b => ENNReal.ofReal (if b then r h / q h else (1 - r h) / (1 - q h))) bad n [] 1
      ≤ p := by
  refine exclusion_safe _ _ bad hp0 hpt hbad (fun h => ?_) (fun _ _ => ENNReal.ofReal_ne_top) n
  have ht0 : 0 ≤ t h := (hq0 h).le.trans (hqt h)
  have h1 : 0 ≤ 1 - t h := by linarith [ht1 h]
  have a : 0 ≤ r h / q h := div_nonneg (hr h) (hq0 h).le
  have b : 0 ≤ (1 - r h) / (1 - q h) :=
    div_nonneg (by linarith [hrq h, hq1 h]) (by linarith [hq1 h])
  simp only [bern, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    if_true, Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (mul_nonneg ht0 a) (mul_nonneg h1 b), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (bernoulli_mean_le_one (hr h) (hrq h) (hqt h) (hq0 h) (hq1 h))

/-! ## Gaussian observations -/

/-- Density of `N(r, v)` over density of `N(q, v)`, at `y`. -/
noncomputable def gaussRatio (v : ℝ≥0) (q r y : ℝ) : ℝ :=
  Real.exp ((r - q) / v * y - (r ^ 2 - q ^ 2) / (2 * v))

theorem gauss_mean_le_one {v : ℝ≥0} (hv : v ≠ 0) {t q r : ℝ} (h : (r - q) * (t - q) ≤ 0) :
    ∫⁻ y, ENNReal.ofReal (gaussRatio v q r y) ∂(gaussianReal t v) ≤ 1 := by
  have hv0 : (0:ℝ) < v := by
    have : 0 < v := pos_iff_ne_zero.2 hv
    exact_mod_cast this
  set c := (r - q) / (v:ℝ) with hc
  set d := (r ^ 2 - q ^ 2) / (2 * (v:ℝ)) with hd
  have e : ∀ y, gaussRatio v q r y = Real.exp (-d) * Real.exp (c * y) := fun y => by
    unfold gaussRatio; rw [← Real.exp_add]; congr 1; simp only [c, d]; ring
  have hint : Integrable (fun y => Real.exp (-d) * Real.exp (c * y)) (gaussianReal t v) :=
    (integrable_exp_mul_gaussianReal c).const_mul _
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun y => by positivity)),
    integral_const_mul, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : ∫ y, Real.exp (c * y) ∂(gaussianReal t v) = Real.exp (t * c + v * c ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := t) (v := v)) c
    simpa [mgf] using this
  rw [hm, ← Real.exp_add, Real.exp_le_one_iff]
  have : -d + (t * c + v * c ^ 2 / 2) = (r - q) * (t - q) / v := by
    simp only [c, d]; field_simp; ring
  rw [this]
  exact div_nonpos_of_nonpos_of_nonneg h hv0.le

/-- **Adaptive Gaussian safety.**  Means `t h` (truth), `q h` (tested type), `r h` (reference), with
the tested type between reference and truth; variance may also depend on the past. -/
theorem gaussian_safe (t q r : List ℝ → ℝ) (v : List ℝ → ℝ≥0) (hv : ∀ h, v h ≠ 0)
    (hord : ∀ h, (r h - q h) * (t h - q h) ≤ 0)
    (bad : List ℝ → ℝ≥0∞ → Prop) [∀ h v, Decidable (bad h v)] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hbad : ∀ h x, bad h x → p⁻¹ ≤ x) (n : ℕ) :
    reachProb (fun h => gaussianReal (t h) (v h))
      (fun h y => ENNReal.ofReal (gaussRatio (v h) (q h) (r h) y)) bad n [] 1 ≤ p :=
  exclusion_safe _ _ bad hp0 hpt hbad (fun h => gauss_mean_le_one (hv h) (hord h))
    (fun _ _ => ENNReal.ofReal_ne_top) n

end SequentialExclusion
