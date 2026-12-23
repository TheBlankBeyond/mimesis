import ImpactAbsorption.DriftingReading

/-!
# Drifting speed reading: the fixed orifice attains the bound
-/

namespace ImpactAbsorption

open Real Set ImpactCore ImpactReduced

variable {g R eps rho : ℝ}

theorem orifice_device (g0 : 0 ≤ g) (R1 : 1 ≤ R) (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) :
    ∃ C, Device C g R eps (1 + log R / exp 1 - eps) := by
  have e1' : eps < 1 := lt_of_le_of_lt e1 (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  rw [← I_Icc R1 e0 e1]
  have hM := masses_Icc R1
  have R0 : 0 < R := by linarith
  set N := R * log (1 / eps) with hN
  have N0 : 0 < N := mul_pos R0 (log_pos (by rw [lt_div_iff₀ e0]; linarith))
  have mono : StrictMono (Θ (Icc 1 R)) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ (Icc 1 R) 0 = 0 := by simp [Θ]
  set J := Θ (Icc 1 R) N with hJ
  have J0 : 0 < J := h0 ▸ mono N0
  show ∃ C, Device C g R eps J
  obtain ⟨tau, tau0, ht⟩ := exists_tau hM J0 (by linarith : (0:ℝ) ≤ N + 1) (mono (by linarith))
  have tc : ContinuousOn tau (Icc 0 1) := fun x hx => (ht x hx).1.continuousAt.continuousWithinAt
  have tau1 : tau 1 = N := by
    have d : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => Θ (Icc 1 R) (tau x) - J * x) 0 x := by
      intro x hx
      have := ((Θ_deriv hM (tau x)).comp x (ht x hx).1).sub ((hasDerivAt_id x).const_mul J)
      refine this.congr_deriv ?_
      have := (G_pos hM (tau x)).ne'
      field_simp
      ring
    have := constant_of_has_deriv_right_zero (f := fun x => Θ (Icc 1 R) (tau x) - J * x) (a := 0)
      (b := 1) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
    simp only [tau0, h0, mul_one, mul_zero, sub_zero] at this
    exact mono.injective (by linarith)
  -- the command, clipped to the stroke so that it is continuous on all of ℝ
  set h : ℝ → ℝ := fun x => J * G (Icc 1 R) (tau (max 0 (min x 1))) with hh
  have clip : ∀ x : ℝ, max 0 (min x 1) ∈ Icc (0:ℝ) 1 :=
    fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have inside : ∀ x ∈ Icc (0:ℝ) 1, max 0 (min x 1) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hc : Continuous h := by
    refine continuous_const.mul ((G_cont hM).comp ?_)
    exact tc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) clip
  have h_nonneg : ∀ x, 0 ≤ h x := fun x => mul_nonneg J0.le (G_pos hM _).le
  set T : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, h t with hT
  have Td : ∀ s, HasDerivAt T (h s) s := fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have T0 : T 0 = 0 := by simp [hT]
  have Ttau : ∀ s ∈ Icc (0:ℝ) 1, T s = tau s := by
    intro s hs
    have sub : uIcc 0 s ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hs
    have : ∫ t in (0:ℝ)..s, h t = tau s - tau 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t htt => ?_) (hc.intervalIntegrable _ _)
      refine (ht t (sub htt)).1.congr_deriv ?_
      simp only [hh, inside t (sub htt)]
    rw [tau0, sub_zero] at this
    exact this
  have sol : ∀ m X u y, 0 < m → Run (fun _ x => h x) g m X u y → ∀ s ∈ Icc 0 X,
      u s = exp (-(T s / m)) := by
    intro m X u y m0 r s hs
    have c : ∀ t ∈ Icc 0 X, u t * exp (T t / m) = u 0 * exp (T 0 / m) := by
      refine constant_of_has_deriv_right_zero (f := fun t => u t * exp (T t / m)) ?_ (fun t ht' => ?_)
      · exact ContinuousOn.mul (fun t ht' => (r.ode t ht').continuousWithinAt)
          (Real.continuous_exp.comp ((continuous_iff_continuousAt.mpr
            (fun x => (Td x).continuousAt)).div_const m)).continuousOn
      · have a := (r.ode t (Ico_subset_Icc_self ht')).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem ht')
        have b := (((Td t).div_const m).exp).hasDerivWithinAt (s := Ici t)
        refine (a.mul b).congr_deriv ?_
        ring
    have := c s hs
    rw [r.init, T0, zero_div, exp_zero, mul_one] at this
    rw [exp_neg]; exact eq_inv_of_mul_eq_one_left this
  refine ⟨fun _ x => h x, fun _ _ _ _ => rfl, fun _ x => h_nonneg x, hc, ?_, ?_, ?_⟩
  · intro m hm X hX u y r
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    have XI : X ∈ Icc (0:ℝ) 1 := hX
    rw [sol m X u y m0 r X (right_mem_Icc.mpr hX.1), Ttau X XI]
    show h X * exp (-(tau X / m)) ≤ J * m
    simp only [hh, inside X XI]
    have key : G (Icc 1 R) (tau X) * exp (-(tau X / m)) ≤ m := by
      refine (mul_le_mul_of_nonneg_right (G_le hM hm _) (exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left key J0.le
  · intro m hm u y r
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    rw [sol m 1 u y m0 r 1 (right_mem_Icc.mpr zero_le_one), Ttau 1 (right_mem_Icc.mpr zero_le_one),
      tau1]
    have le : log (1 / eps) ≤ N / m := by
      rw [le_div_iff₀ m0, hN, mul_comm R]
      exact mul_le_mul_of_nonneg_left hm.2 (log_nonneg (by rw [le_div_iff₀ e0]; linarith))
    calc exp (-(N / m)) ≤ exp (-log (1 / eps)) := exp_le_exp.mpr (by linarith)
      _ = eps := by rw [one_div, log_inv, neg_neg, exp_log e0]
  · intro x hx hle
    have hle' : T x ≤ 2 * g * R := hle
    set u := fun s => exp (-(T s / R)) with hu
    have Tmono : Monotone T := monotone_of_hasDerivAt_nonneg Td h_nonneg
    refine ⟨u, fun s => max (min (exp (-g)) (u s * exp g)) (u s * exp (-g)),
      ⟨by simp [hu, T0], fun s _ => ?_, fun s _ => ?_⟩, hc, fun s hs => ?_⟩
    · have le : u s * exp (-g) ≤ u s * exp g :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) le⟩
    · have := (((Td s).div_const R).neg).exp
      refine this.hasDerivWithinAt.congr_deriv ?_
      simp only [hu, Pi.neg_apply]; ring
    · have a : 0 ≤ T s / R := div_nonneg (T0 ▸ Tmono hs.1) R0.le
      have b : T s / R ≤ 2 * g := by
        rw [div_le_iff₀ R0]; exact (Tmono hs.2).trans hle'
      have h1 : exp (-g) ≤ u s * exp g := by
        simp only [hu]; rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have h2 : u s * exp (-g) ≤ exp (-g) :=
        mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
      show max (min (exp (-g)) (u s * exp g)) (u s * exp (-g)) = exp (-g)
      rw [min_eq_left h1, max_eq_left h2]

/-- The best ratio is exactly `1 + log R / e - eps` for `g ≥ 1/2`, within the class `Device`. -/
theorem drifting_reading_exact (R1 : 1 ≤ R) (hg : 1/2 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) :
    IsLeast {rho | 0 ≤ rho ∧ ∃ C, Device C g R eps rho} (1 + log R / exp 1 - eps) := by
  refine ⟨⟨?_, orifice_device (by linarith) R1 e0 e1⟩,
    fun rho ⟨r0, C, d⟩ => drifting_reading_bound R1 hg e0 e1 r0 d⟩
  have : 0 ≤ log R / exp 1 := div_nonneg (log_nonneg R1) (exp_pos _).le
  have : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  linarith

end ImpactAbsorption
