import ImpactAbsorption.EnergyOverlap

/-!
# Drifting speed reading: the reduced inequalities

`H x ≥ 0` is the damper setting under a frozen reading and `tau x = ∫₀ˣ H`. The consistency of the reading is a
hypothesis here; `DriftingReading` derives it from a model of the controller.
-/

namespace ImpactReduced

open Real Set ImpactCore

/-- If `H ≤ rho * ψ(∫H)` then `∫₀^{∫₀¹H} dT/ψ ≤ rho`. -/
lemma accounting {H ψ : ℝ → ℝ} {rho : ℝ} (Hc : Continuous H) (ψc : Continuous ψ) (ψp : ∀ T, 0 < ψ T)
    (H0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x)
    (b : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (∫ t in (0:ℝ)..x, H t) → H x ≤ rho * ψ (∫ t in (0:ℝ)..x, H t)) :
    ∫ s in (0:ℝ)..(∫ t in (0:ℝ)..1, H t), (ψ s)⁻¹ ≤ rho := by
  set tau := fun x => ∫ t in (0:ℝ)..x, H t with ht
  have td : ∀ x, HasDerivAt tau (H x) x := fun x => (Hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have ic : Continuous (fun s => (ψ s)⁻¹) := ψc.inv₀ (fun s => (ψp s).ne')
  set Ψ := fun w => ∫ s in (0:ℝ)..w, (ψ s)⁻¹ with hΨ
  have Ψd : ∀ w, HasDerivAt Ψ (ψ w)⁻¹ w := fun w => (ic.integral_hasStrictDerivAt 0 w).hasDerivAt
  have mono : AntitoneOn (fun x => Ψ (tau x) - rho * x) (Icc 0 1) := by
    have d : ∀ x, HasDerivAt (fun x => Ψ (tau x) - rho * x) ((ψ (tau x))⁻¹ * H x - rho * 1) x :=
      fun x => ((Ψd (tau x)).comp x (td x)).sub ((hasDerivAt_id x).const_mul rho)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) (fun x hx => ?_)
    have xI := interior_subset hx
    have t0 : 0 ≤ tau x := intervalIntegral.integral_nonneg xI.1
      (fun t h => H0 t ⟨h.1, h.2.trans xI.2⟩)
    have : (ψ (tau x))⁻¹ * H x ≤ rho := by
      rw [inv_mul_le_iff₀ (ψp _), mul_comm]; exact b x xI t0
    linarith
  have := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have t00 : tau 0 = 0 := by simp [ht]
  have Ψ0 : Ψ 0 = 0 := by simp [hΨ]
  simp only [t00, Ψ0, mul_zero, sub_zero, mul_one] at this
  show Ψ (tau 1) ≤ rho
  linarith

variable {H : ℝ → ℝ} {R g eps rho : ℝ}

/-- `g ≥ 1/2`: the same bound as for one fixed orifice. -/
theorem reduced_bound_large_error (hR : 1 ≤ R) (hg : 1/2 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ exp (-1))
    (rho0 : 0 ≤ rho) (Hc : Continuous H) (H0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x)
    (sense : ∀ x ∈ Icc (0:ℝ) 1, ∀ m ∈ Icc 1 R, (∫ t in (0:ℝ)..x, H t) ≤ 2 * g * m →
      H x ≤ rho * m * exp ((∫ t in (0:ℝ)..x, H t) / m))
    (heavy : ∀ x ∈ Icc (0:ℝ) 1, H x ≤ rho * R * exp ((∫ t in (0:ℝ)..x, H t) / R))
    (stop : R * log (1 / eps) ≤ ∫ t in (0:ℝ)..1, H t) :
    1 + log R / exp 1 - eps ≤ rho := by
  have hM := masses_Icc hR
  have R0 : 0 < R := by linarith
  have key : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (∫ t in (0:ℝ)..x, H t) →
      H x ≤ rho * G (Icc 1 R) (∫ t in (0:ℝ)..x, H t) := by
    intro x hx t0
    set T := ∫ t in (0:ℝ)..x, H t with hT
    rcases lt_or_ge R T with c | c
    · -- above R the minimiser is R
      have e : G (Icc 1 R) T = R * exp (T / R) := by
        refine le_antisymm (G_le hM ⟨hR, le_rfl⟩ T) ?_
        obtain ⟨mu, hmu, em⟩ := exists_min hM T
        have mu0 : 0 < mu := lt_of_lt_of_le one_pos hmu.1
        have l : log R + T / R ≤ log mu + T / mu := by
          have a := log_le_sub_one_of_pos (div_pos R0 mu0)
          rw [log_div R0.ne' mu0.ne'] at a
          have b : R * (1 / mu - 1 / R) ≤ T * (1 / mu - 1 / R) :=
            mul_le_mul_of_nonneg_right c.le (sub_nonneg.mpr (one_div_le_one_div_of_le mu0 hmu.2))
          have d : R * (1 / mu - 1 / R) = R / mu - 1 := by field_simp
          have f : T * (1 / mu - 1 / R) = T / mu - T / R := by ring
          linarith
        have := exp_le_exp.mpr l
        rw [exp_add, exp_add, exp_log R0, exp_log mu0] at this
        rw [em]; exact this
      rw [e, ← mul_assoc]; exact heavy x hx
    · obtain ⟨mu, hmu, em⟩ := exists_min hM T
      have mu0 : 0 < mu := lt_of_lt_of_le one_pos hmu.1
      -- the clipped mass max 1 T is always consistent, and is at least as good
      set m := max 1 T with hm
      have mI : m ∈ Icc 1 R := ⟨le_max_left _ _, max_le hR c⟩
      have Tm : T ≤ 2 * g * m := by
        have : m ≤ 2 * g * m :=
          le_mul_of_one_le_left (le_trans zero_le_one mI.1) (by linarith)
        exact (le_max_right _ _).trans this
      have best : m * exp (T / m) ≤ mu * exp (T / mu) := by
        have m0 : 0 < m := lt_of_lt_of_le one_pos mI.1
        have l : log m + T / m ≤ log mu + T / mu := by
          rcases le_total T 1 with c1 | c1
          · have e : m = 1 := max_eq_left c1
            rw [e, log_one, zero_add, div_one]
            have a := one_sub_inv_le_log_of_pos mu0
            have b : T * (1 - mu⁻¹) ≤ 1 * (1 - mu⁻¹) :=
              mul_le_mul_of_nonneg_right c1 (sub_nonneg.mpr (inv_le_one_of_one_le₀ hmu.1))
            rw [div_eq_mul_inv]; nlinarith
          · have e : m = T := max_eq_right c1
            have T0 : 0 < T := by linarith
            have a := log_le_sub_one_of_pos (div_pos T0 mu0)
            rw [log_div T0.ne' mu0.ne'] at a
            rw [e, div_self T0.ne']; linarith
        have := exp_le_exp.mpr l
        rwa [exp_add, exp_add, exp_log m0, exp_log mu0] at this
      calc H x ≤ rho * m * exp (T / m) := sense x hx m mI Tm
        _ = rho * (m * exp (T / m)) := by ring
        _ ≤ rho * (mu * exp (T / mu)) := mul_le_mul_of_nonneg_left best rho0
        _ = rho * G (Icc 1 R) T := by rw [em]
  have a := accounting Hc (G_cont hM) (G_pos hM) H0 key
  have mono : StrictMono (Θ (Icc 1 R)) := strictMono_of_deriv_pos
    (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  rw [← I_Icc hR e0 e1]
  exact (mono.monotone stop).trans a

/-- **0 < g < 1/2.** -/
theorem reduced_bound_small_error (hR : 1 ≤ R) (g0 : 0 < g) (hg : g ≤ 1/2) (e0 : 0 < eps) (e1 : eps ≤ exp (-1))
    (Hc : Continuous H) (H0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ H x)
    (sense : ∀ x ∈ Icc (0:ℝ) 1, ∀ m ∈ Icc 1 R, (∫ t in (0:ℝ)..x, H t) ≤ 2 * g * m →
      H x ≤ rho * m * exp ((∫ t in (0:ℝ)..x, H t) / m))
    (heavy : ∀ x ∈ Icc (0:ℝ) 1, H x ≤ rho * R * exp ((∫ t in (0:ℝ)..x, H t) / R))
    (stop : R * log (1 / eps) ≤ ∫ t in (0:ℝ)..1, H t) :
    1 - eps + 2 * g * exp (-(2 * g)) * log R ≤ rho := by
  have R0 : 0 < R := by linarith
  set a := 2 * g with ha
  have a0 : 0 < a := by rw [ha]; linarith
  have a1 : a ≤ 1 := by rw [ha]; linarith
  have aR : a ≤ a * R := le_mul_of_one_le_right a0.le hR
  set ψ : ℝ → ℝ := fun T => if T ≤ a then exp T else
    if T ≤ a * R then T / a * exp a else R * exp (T / R) with hψ
  have ψc : Continuous ψ := by
    refine Continuous.if_le continuous_exp ?_ continuous_id continuous_const (fun T hT => ?_)
    · refine Continuous.if_le ((continuous_id.div_const a).mul continuous_const)
        (continuous_const.mul (continuous_exp.comp (continuous_id.div_const R)))
        continuous_id continuous_const (fun T hT => ?_)
      subst hT
      rw [mul_div_cancel_left₀ R a0.ne', mul_div_cancel_right₀ a R0.ne']
    · subst hT
      rw [if_pos aR, div_self a0.ne', one_mul]
  have ψp : ∀ T, 0 < ψ T := by
    intro T
    simp only [hψ]
    split_ifs with h1 h2
    · exact exp_pos _
    · exact mul_pos (div_pos (a0.trans (not_le.mp h1)) a0) (exp_pos _)
    · exact mul_pos R0 (exp_pos _)
  have key : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (∫ t in (0:ℝ)..x, H t) →
      H x ≤ rho * ψ (∫ t in (0:ℝ)..x, H t) := by
    intro x hx _
    set T := ∫ t in (0:ℝ)..x, H t with hT
    simp only [hψ]
    split_ifs with h1 h2
    · have := sense x hx 1 ⟨le_rfl, hR⟩ (by rw [mul_one]; exact h1)
      simpa using this
    · have h1' := not_le.mp h1
      have T0 : 0 < T := a0.trans h1'
      have mI : T / a ∈ Icc 1 R :=
        ⟨(one_le_div a0).mpr h1'.le, by rw [div_le_iff₀ a0, mul_comm]; exact h2⟩
      have := sense x hx (T / a) mI (by rw [mul_div_cancel₀ _ a0.ne'])
      rw [div_div_cancel₀ T0.ne'] at this
      rw [← mul_assoc]; exact this
    · rw [← mul_assoc]; exact heavy x hx
  have acc := accounting Hc ψc ψp H0 key
  set N := R * log (1 / eps) with hN
  have L1 : 1 ≤ log (1 / eps) := by
    have := log_le_log e0 e1
    rw [log_exp] at this
    rw [one_div, log_inv]; linarith
  have RN : R ≤ N := le_mul_of_one_le_right R0.le L1
  have aRN : a * R ≤ N := (mul_le_of_le_one_left R0.le a1).trans RN
  have ic : ∀ p q : ℝ, IntervalIntegrable (fun s => (ψ s)⁻¹) MeasureTheory.volume p q :=
    fun p q => (ψc.inv₀ (fun s => (ψp s).ne')).intervalIntegrable p q
  have p1 : ∫ s in (0:ℝ)..a, (ψ s)⁻¹ = 1 - exp (-a) := by
    rw [intervalIntegral.integral_congr (g := fun s => exp (-s)) (fun s hs => by
      rw [uIcc_of_le a0.le] at hs
      simp only [hψ, if_pos hs.2, exp_neg])]
    rw [intervalIntegral.integral_comp_neg (f := exp), integral_exp, neg_zero, exp_zero]
  have p2 : ∫ s in a..a * R, (ψ s)⁻¹ = a * exp (-a) * log R := by
    rw [intervalIntegral.integral_congr (g := fun s => (a * exp (-a)) * s⁻¹) (fun s hs => by
      rw [uIcc_of_le aR] at hs
      rcases eq_or_lt_of_le hs.1 with e | lt
      · subst e
        simp only [hψ, if_pos (le_refl a), exp_neg]; field_simp
      · simp only [hψ, if_neg (not_le.mpr lt), if_pos hs.2, exp_neg]
        have := (a0.trans lt).ne'
        field_simp)]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos a0 (mul_pos a0 R0),
      mul_div_cancel_left₀ R a0.ne']
  have p3 : ∫ s in a * R..N, (ψ s)⁻¹ = exp (-a) - eps := by
    have d : ∀ s ∈ uIcc (a * R) N, HasDerivAt (fun s => -exp (-(s / R))) (R * exp (s / R))⁻¹ s := by
      intro s _
      have := (((hasDerivAt_id s).div_const R).neg.exp).neg
      refine this.congr_deriv ?_
      simp only [id, Pi.neg_apply, exp_neg, mul_inv]; ring
    have ce : Continuous (fun s => (R * exp (s / R))⁻¹) :=
      (continuous_const.mul (continuous_exp.comp (continuous_id.div_const R))).inv₀
        (fun s => (mul_pos R0 (exp_pos _)).ne')
    rw [intervalIntegral.integral_congr (g := fun s => (R * exp (s / R))⁻¹) (fun s hs => by
        rw [uIcc_of_le aRN] at hs
        have h1 : a ≤ s := aR.trans hs.1
        rcases eq_or_lt_of_le hs.1 with e | lt
        · have : ψ s = R * exp (s / R) := by
            rw [← e]
            simp only [hψ]
            split_ifs with c1 c2
            · have q : a * R = a := le_antisymm c1 aR
              have : R = 1 := by
                have := mul_left_cancel₀ a0.ne' (q.trans (mul_one a).symm); exact this
              rw [this]; simp
            · rw [mul_div_cancel_left₀ R a0.ne', mul_div_cancel_right₀ a R0.ne']
            · exact absurd le_rfl c2
          simp only [this]
        · have c1 : ¬ s ≤ a := not_le.mpr (lt_of_le_of_lt aR lt)
          simp only [hψ, if_neg c1, if_neg (not_le.mpr lt)]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt d (ce.intervalIntegrable _ _)]
    have e : N / R = log (1 / eps) := by rw [hN]; field_simp
    rw [e, mul_div_cancel_right₀ a R0.ne', one_div, log_inv, neg_neg, exp_log e0]; ring
  have total : ∫ s in (0:ℝ)..N, (ψ s)⁻¹ = 1 - eps + a * exp (-a) * log R := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 (a * R)) (ic (a * R) N),
      ← intervalIntegral.integral_add_adjacent_intervals (ic 0 a) (ic a (a * R)), p1, p2, p3]
    ring
  rw [← total]
  refine le_trans ?_ acc
  rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 N) (ic N (∫ t in (0:ℝ)..1, H t))]
  have : 0 ≤ ∫ s in N..(∫ t in (0:ℝ)..1, H t), (ψ s)⁻¹ :=
    intervalIntegral.integral_nonneg stop (fun s _ => (inv_pos.mpr (ψp s)).le)
  linarith

end ImpactReduced
