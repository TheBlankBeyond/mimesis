import ImpactAbsorption.DriftingReadingReduced

/-!
# Drifting speed reading: lower bounds with the controller model

A controller is a causal map from the reading signal, as a function of position, to the damper setting. The
adversary freezes the reading at `exp (-g)` while that is legitimate. The class `Device` assumes that the closed
loop of the heaviest body is solvable after any legitimate frozen prefix.
-/

namespace ImpactAbsorption

open Real Set ImpactCore ImpactReduced

variable {C : (ℝ → ℝ) → ℝ → ℝ} {g m R X eps rho : ℝ} {u y : ℝ → ℝ}

/-- The output at `x` depends only on the readings on `[0, x]`. -/
def Causal (C : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ y y' : ℝ → ℝ, ∀ x, (∀ s ∈ Icc 0 x, y s = y' s) → C y x = C y' x

/-- A closed-loop run of body `m` on `[0, X]` with arrival `u = 1`: readings within a factor `exp g`
of the true `u`, at every point, and `du/dx = -H u / m` with `H = C y`. -/
structure Run (C : (ℝ → ℝ) → ℝ → ℝ) (g m X : ℝ) (u y : ℝ → ℝ) : Prop where
  init : u 0 = 1
  read : ∀ s ∈ Icc 0 X, u s * exp (-g) ≤ y s ∧ y s ≤ u s * exp g
  ode : ∀ s ∈ Icc 0 X, HasDerivWithinAt u (-(C y s * u s / m)) (Icc 0 X) s

/-- What the device must guarantee: force `H u <= rho m` on every run, `u(1) <= eps` on complete runs,
and the closed loop of the heaviest body is solvable after any legitimate frozen-reading prefix
(`sanity` below shows that the class is not empty). -/
structure Device (C : (ℝ → ℝ) → ℝ → ℝ) (g R eps rho : ℝ) : Prop where
  causal : Causal C
  nonneg : ∀ y x, 0 ≤ C y x
  frozen_cont : Continuous (C (fun _ => exp (-g)))
  limit : ∀ m ∈ Icc 1 R, ∀ X ∈ Icc (0:ℝ) 1, ∀ u y, Run C g m X u y → C y X * u X ≤ rho * m
  stop : ∀ m ∈ Icc 1 R, ∀ u y, Run C g m 1 u y → u 1 ≤ eps
  solvable : ∀ x ∈ Icc (0:ℝ) 1,
    (∫ t in (0:ℝ)..x, C (fun _ => exp (-g)) t) ≤ 2 * g * R → ∃ u y, Run C g R 1 u y ∧ Continuous (C y) ∧
    ∀ s ∈ Icc 0 x, y s = exp (-g)

/-- From a device to the hypotheses of `reduced_bound_large_error` / `reduced_bound_small_error`. -/
theorem reduce (g0 : 0 < g) (hR : 1 ≤ R) (e0 : 0 < eps) (d : Device C g R eps rho) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ m ∈ Icc 1 R, (∫ t in (0:ℝ)..x, H t) ≤ 2 * g * m →
        H x ≤ rho * m * exp ((∫ t in (0:ℝ)..x, H t) / m)) ∧
      (∀ x ∈ Icc (0:ℝ) 1, H x ≤ rho * R * exp ((∫ t in (0:ℝ)..x, H t) / R)) ∧
      R * log (1 / eps) ≤ ∫ t in (0:ℝ)..1, H t := by
  have R0 : 0 < R := by linarith
  set F := C (fun _ => exp (-g)) with hF
  have Fc : Continuous F := d.frozen_cont
  set tf := fun x => ∫ t in (0:ℝ)..x, F t with htf
  have tfd : ∀ x, HasDerivAt tf (F x) x := fun x => (Fc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have tfc : Continuous tf := continuous_iff_continuousAt.mpr (fun x => (tfd x).continuousAt)
  have tf0 : tf 0 = 0 := by simp [htf]
  have tfmono : Monotone tf := monotone_of_hasDerivAt_nonneg tfd (fun x => d.nonneg _ _)
  -- the end of the frozen phase
  have ex : ∃ z ∈ Icc (0:ℝ) 1, tf z ≤ 2 * g * R ∧ (z < 1 → tf z = 2 * g * R) := by
    rcases le_or_gt (tf 1) (2 * g * R) with h | h
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, h, fun c => absurd c (lt_irrefl _)⟩
    · have : 2 * g * R ∈ Icc (tf 0) (tf 1) := by
        rw [tf0]; exact ⟨by positivity, h.le⟩
      obtain ⟨z, hz, e⟩ := intermediate_value_Icc zero_le_one tfc.continuousOn this
      exact ⟨z, hz, e.le, fun _ => e⟩
  obtain ⟨z, hz, tz, tzeq⟩ := ex
  obtain ⟨u, y, run, Hc, froz⟩ := d.solvable z hz tz
  set H := C y with hH
  have same : ∀ x ∈ Icc 0 z, H x = F x := fun x hx =>
    d.causal y _ x (fun s hs => froz s ⟨hs.1, hs.2.trans hx.2⟩)
  set tau := fun x => ∫ t in (0:ℝ)..x, H t with htau
  have td : ∀ x, HasDerivAt tau (H x) x := fun x => (Hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have taumono : Monotone tau := monotone_of_hasDerivAt_nonneg td (fun x => d.nonneg _ _)
  have tsame : ∀ x ∈ Icc 0 z, tau x = tf x := by
    intro x hx
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hx.1] at ht
    exact same t ⟨ht.1, ht.2.trans hx.2⟩
  -- frozen runs
  have frozen : ∀ x ∈ Icc 0 z, ∀ m ∈ Icc 1 R, tf x ≤ 2 * g * m → F x ≤ rho * m * exp (tf x / m) := by
    intro x hx m hm htx
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    have xI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hz.2⟩
    have r : Run C g m x (fun s => exp (-(tf s / m))) (fun _ => exp (-g)) := by
      refine ⟨by simp [tf0], fun s hs => ?_, fun s _ => ?_⟩
      · have a : 0 ≤ tf s := tf0 ▸ tfmono hs.1
        have b : tf s / m ≤ 2 * g := by
          rw [div_le_iff₀ m0]; exact (tfmono hs.2).trans htx
        have a' : 0 ≤ tf s / m := div_nonneg a m0.le
        rw [← exp_add, ← exp_add]
        exact ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩
      · have := (((tfd s).div_const m).neg).exp
        refine this.hasDerivWithinAt.congr_deriv ?_
        simp only [← hF, Pi.neg_apply]; ring
    have := d.limit m hm x xI _ _ r
    rw [← hF, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
    exact this
  -- the heaviest body's run
  have uform : ∀ s ∈ Icc (0:ℝ) 1, u s = exp (-(tau s / R)) := by
    have k : ∀ s ∈ Icc (0:ℝ) 1, u s * exp (tau s / R) = u 0 * exp (tau 0 / R) := by
      refine constant_of_has_deriv_right_zero (f := fun s => u s * exp (tau s / R)) ?_
        (fun s hs => ?_)
      · exact ContinuousOn.mul (fun s hs => (run.ode s hs).continuousWithinAt)
          (continuous_exp.comp ((continuous_iff_continuousAt.mpr
            (fun x => (td x).continuousAt)).div_const R)).continuousOn
      · have a := (run.ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs)
        have b := (((td s).div_const R).exp).hasDerivWithinAt (s := Ici s)
        refine (a.mul b).congr_deriv ?_
        rw [← hH]; ring
    intro s hs
    have := k s hs
    have t0 : tau 0 = 0 := by simp [htau]
    rw [run.init, t0, zero_div, exp_zero, mul_one] at this
    rw [exp_neg]; exact eq_inv_of_mul_eq_one_left this
  have Rm : R ∈ Icc 1 R := right_mem_Icc.mpr hR
  have heavy : ∀ x ∈ Icc (0:ℝ) 1, H x ≤ rho * R * exp (tau x / R) := by
    intro x hx
    have r : Run C g R x u y := ⟨run.init,
      fun s hs => run.read s ⟨hs.1, hs.2.trans hx.2⟩,
      fun s hs => (run.ode s ⟨hs.1, hs.2.trans hx.2⟩).mono (Icc_subset_Icc_right hx.2)⟩
    have := d.limit R Rm x hx _ _ r
    rw [← hH, uform x hx, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
    exact this
  refine ⟨H, Hc, fun x _ => d.nonneg _ _, fun x hx m hm htx => ?_, heavy, ?_⟩
  · change tau x ≤ 2 * g * m at htx
    show H x ≤ rho * m * exp (tau x / m)
    rcases le_or_gt x z with h | h
    · have xz : x ∈ Icc 0 z := ⟨hx.1, h⟩
      rw [tsame x xz] at htx ⊢
      rw [same x xz]
      exact frozen x xz m hm htx
    · have zz : z ∈ Icc 0 z := right_mem_Icc.mpr hz.1
      have a : 2 * g * R ≤ tau x := by
        rw [← tzeq (h.trans_le hx.2), ← tsame z zz]; exact taumono h.le
      have : m = R := by
        refine le_antisymm hm.2 ?_
        have := a.trans htx
        exact le_of_mul_le_mul_left this (by positivity)
      rw [this]; exact heavy x hx
  · have a := d.stop R Rm u y run
    rw [uform 1 (right_mem_Icc.mpr zero_le_one)] at a
    have := log_le_log (exp_pos _) a
    rw [log_exp] at this
    show R * log (1 / eps) ≤ tau 1
    have h : -log eps ≤ tau 1 / R := by linarith
    rw [le_div_iff₀ R0] at h
    rw [one_div, log_inv]; linarith

/-- For `g ≥ 1/2` no controller in the class `Device` has ratio below that of the fixed orifice. -/
theorem drifting_reading_bound (hR : 1 ≤ R) (hg : 1/2 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ exp (-1))
    (rho0 : 0 ≤ rho) (d : Device C g R eps rho) : 1 + log R / exp 1 - eps ≤ rho := by
  obtain ⟨H, Hc, H0, s, h, st⟩ := reduce (by linarith) hR e0 d
  exact reduced_bound_large_error hR hg e0 e1 rho0 Hc H0 s h st

/-- Lower bound for `g ≤ 1/2`. -/
theorem drifting_reading_small_error (hR : 1 ≤ R) (g0 : 0 < g) (hg : g ≤ 1/2) (e0 : 0 < eps)
    (e1 : eps ≤ exp (-1)) (d : Device C g R eps rho) :
    1 - eps + 2 * g * exp (-(2 * g)) * log R ≤ rho := by
  obtain ⟨H, Hc, H0, s, h, st⟩ := reduce g0 hR e0 d
  exact reduced_bound_small_error hR g0 hg e0 e1 Hc H0 s h st

/-- Non-vacuity: a controller that ignores its readings and applies a constant setting is a `Device`
for a large enough `rho`. -/
theorem sanity (g0 : 0 < g) (hR : 1 ≤ R) (e0 : 0 < eps) (e1 : eps < 1) :
    Device (fun _ _ => R * log (1/eps)) g R eps (R * log (1/eps)) := by
  have R0 : 0 < R := by linarith
  set k := R * log (1/eps) with hk
  have k0 : 0 ≤ k := mul_nonneg R0.le (log_nonneg (by rw [le_div_iff₀ e0]; linarith))
  have sol : ∀ m X u y, 0 < m → Run (fun _ _ => k) g m X u y → ∀ s ∈ Icc 0 X,
      u s = exp (-(k * s / m)) := by
    intro m X u y m0 r s hs
    have c : ∀ t ∈ Icc 0 X, u t * exp (k * t / m) = u 0 * exp (k * 0 / m) := by
      refine constant_of_has_deriv_right_zero (f := fun t => u t * exp (k * t / m)) ?_ (fun t ht => ?_)
      · exact ContinuousOn.mul (fun t ht => (r.ode t ht).continuousWithinAt)
          (by fun_prop : Continuous fun t => exp (k * t / m)).continuousOn
      · have a := (r.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht)
        have b := ((((hasDerivAt_id t).const_mul k).div_const m).exp).hasDerivWithinAt (s := Ici t)
        refine (a.mul b).congr_deriv ?_
        simp only [id_eq]; ring
    have := c s hs
    rw [r.init, mul_zero, zero_div, exp_zero, mul_one] at this
    rw [exp_neg]; exact eq_inv_of_mul_eq_one_left this
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => k0, continuous_const, ?_, ?_, ?_⟩
  · intro m hm X hX u y r
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    rw [sol m X u y m0 r X (right_mem_Icc.mpr hX.1)]
    have : exp (-(k * X / m)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg k0 hX.1) m0.le))
    calc k * exp (-(k * X / m)) ≤ k * 1 := mul_le_mul_of_nonneg_left this k0
      _ ≤ k * m := mul_le_mul_of_nonneg_left hm.1 k0
  · intro m hm u y r
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    rw [sol m 1 u y m0 r 1 (right_mem_Icc.mpr zero_le_one), mul_one]
    have : log (1/eps) ≤ k / m := by
      rw [le_div_iff₀ m0, hk, mul_comm R]
      exact mul_le_mul_of_nonneg_left hm.2 (log_nonneg (by rw [le_div_iff₀ e0]; linarith))
    calc exp (-(k / m)) ≤ exp (-log (1/eps)) := exp_le_exp.mpr (by linarith)
      _ = eps := by rw [one_div, log_inv, neg_neg, exp_log e0]
  · intro x hx h
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    set u := fun s => exp (-(k * s / R)) with hu
    refine ⟨u, fun s => max (min (exp (-g)) (u s * exp g)) (u s * exp (-g)),
      ⟨by simp [hu], fun s _ => ?_, fun s _ => ?_⟩, continuous_const, fun s hs => ?_⟩
    · have le : u s * exp (-g) ≤ u s * exp g :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) le⟩
    · have := ((((hasDerivAt_id s).const_mul k).div_const R).neg).exp
      refine this.hasDerivWithinAt.congr_deriv ?_
      simp only [hu, id_eq, Pi.neg_apply]; ring
    · have a : 0 ≤ k * s / R := div_nonneg (mul_nonneg k0 hs.1) R0.le
      have b : k * s / R ≤ 2 * g := by
        rw [div_le_iff₀ R0]
        have := mul_le_mul_of_nonneg_left hs.2 k0
        linarith
      have h1 : exp (-g) ≤ u s * exp g := by
        simp only [hu]; rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have h2 : u s * exp (-g) ≤ exp (-g) :=
        mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
      show max (min (exp (-g)) (u s * exp g)) (u s * exp (-g)) = exp (-g)
      rw [min_eq_left h1, max_eq_left h2]

end ImpactAbsorption
