import ImpactAbsorption.EnergyOverlap

/-!
# The sliding roof: a finite ratio for every mass range

`Phi x u = K * max (u - s x) 0` with `s' = -rho * max s lam`, `rho = 1 + log (1/lam) - e`, `s 0 = 1`.
-/

namespace ImpactCore

open Real Set Filter Topology

noncomputable def roof (lam rho x : ℝ) : ℝ :=
  if rho * x ≤ log (1/lam) then exp (-(rho * x)) else lam * (1 + log (1/lam) - rho * x)

lemma exp_junction {lam : ℝ} (l0 : 0 < lam) : exp (-log (1/lam)) = lam := by
  rw [one_div, log_inv, neg_neg, exp_log l0]

lemma roof_deriv {lam rho : ℝ} (l0 : 0 < lam) (r0 : 0 < rho) (x : ℝ) :
    HasDerivAt (roof lam rho) (-(rho * max (roof lam rho x) lam)) x := by
  set L := log (1/lam) with hL
  have e0 : exp (-L) = lam := exp_junction l0
  have d1 : ∀ y, HasDerivAt (fun x => exp (-(rho * x))) (-(rho * exp (-(rho * y)))) y := by
    intro y
    have := (((hasDerivAt_id y).const_mul rho).neg).exp
    refine this.congr_deriv ?_
    simp [mul_comm]
  have d2 : ∀ y, HasDerivAt (fun x => lam * (1 + L - rho * x)) (-(rho * lam)) y := by
    intro y
    have := (((hasDerivAt_id y).const_mul rho).const_sub (1 + L)).const_mul lam
    refine this.congr_deriv ?_
    ring
  have big : ∀ y, rho * y ≤ L → lam ≤ exp (-(rho * y)) := fun y hy => by
    rw [← e0]; exact exp_le_exp.mpr (by linarith)
  have small : ∀ y, L ≤ rho * y → lam * (1 + L - rho * y) ≤ lam := fun y hy =>
    mul_le_of_le_one_right l0.le (by linarith)
  rcases lt_trichotomy (rho * x) L with c | c | c
  · have ev : roof lam rho =ᶠ[𝓝 x] fun x => exp (-(rho * x)) := by
      have : ∀ᶠ y in 𝓝 x, rho * y < L :=
        (continuous_const.mul continuous_id).continuousAt.eventually_lt_const c
      filter_upwards [this] with y hy
      simp only [roof, ← hL, if_pos hy.le]
    have vx : roof lam rho x = exp (-(rho * x)) := by simp only [roof, ← hL, if_pos c.le]
    rw [vx, max_eq_left (big x c.le)]
    exact (d1 x).congr_of_eventuallyEq ev
  · have vx : roof lam rho x = lam := by
      simp only [roof, ← hL, if_pos c.le]; rw [c, e0]
    rw [vx, max_self]
    have left : HasDerivWithinAt (roof lam rho) (-(rho * lam)) (Iic x) x := by
      have := (d1 x).hasDerivWithinAt (s := Iic x)
      rw [c, e0] at this
      refine this.congr (fun y hy => ?_) (by rw [vx, c, e0])
      have : rho * y ≤ L := c ▸ mul_le_mul_of_nonneg_left hy r0.le
      simp only [roof, ← hL, if_pos this]
    have right : HasDerivWithinAt (roof lam rho) (-(rho * lam)) (Ici x) x := by
      refine ((d2 x).hasDerivWithinAt (s := Ici x)).congr (fun y hy => ?_)
        (by rw [vx, c]; ring)
      rcases eq_or_lt_of_le (show x ≤ y from hy) with e | lt
      · subst e; rw [vx, c]; ring
      · have : ¬ rho * y ≤ L := not_le.mpr (c ▸ mul_lt_mul_of_pos_left lt r0)
        simp only [roof, ← hL, if_neg this]
    have := left.union right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have ev : roof lam rho =ᶠ[𝓝 x] fun x => lam * (1 + L - rho * x) := by
      have : ∀ᶠ y in 𝓝 x, L < rho * y :=
        (continuous_const.mul continuous_id).continuousAt.eventually_const_lt c
      filter_upwards [this] with y hy
      simp only [roof, ← hL, if_neg (not_le.mpr hy)]
    have vx : roof lam rho x = lam * (1 + L - rho * x) := by
      simp only [roof, ← hL, if_neg (not_le.mpr c)]
    rw [vx, max_eq_right (small x c.le)]
    exact (d2 x).congr_of_eventuallyEq ev

/-- For every `0 < e < eps ≤ 1` the ratio `1 + log (1/lam) - e` is achievable, whatever the mass set. -/
theorem roof_attains {M : Set ℝ} {R lam eps e : ℝ} (hM : Masses M R) (l0 : 0 < lam) (l1 : lam ≤ 1)
    (e0 : 0 < e) (ee : e < eps) (e1 : eps ≤ 1) :
    ∃ Phi, Admissible Phi ∧ HasRatio M lam eps Phi (1 + log (1/lam) - e) ∧
      ∀ m ∈ M, ∀ u0 > 0, ∃ v, Motion Phi m u0 1 v := by
  set L := log (1/lam) with hL
  set rho := 1 + L - e with hrho
  have L0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ l0]; linarith)
  have r0 : 0 < rho := by rw [hrho]; linarith
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  set s := roof lam rho with hs
  have sd : ∀ x, HasDerivAt s (-(rho * max (s x) lam)) x := roof_deriv l0 r0
  have sc : Continuous s := continuous_iff_continuousAt.mpr (fun x => (sd x).continuousAt)
  have santi : Antitone s := by
    refine antitone_of_hasDerivAt_nonpos sd (fun x => ?_)
    have : 0 ≤ rho * max (s x) lam := mul_nonneg r0.le (l0.le.trans (le_max_right _ _))
    exact neg_nonpos.mpr this
  have s1 : s 1 = lam * e := by
    have : ¬ rho * 1 ≤ L := by rw [hrho]; linarith
    simp only [hs, roof, ← hL, if_neg this]; rw [hrho]; ring
  have spos : ∀ x ≤ (1:ℝ), 0 < s x := fun x hx =>
    lt_of_lt_of_le (s1 ▸ mul_pos l0 e0) (santi hx)
  set K := rho * R / (lam * (eps - e)) with hK
  have le0 : 0 < lam * (eps - e) := mul_pos l0 (by linarith)
  have K0 : 0 < K := div_pos (mul_pos r0 (by linarith)) le0
  set Phi : ℝ → ℝ → ℝ := fun x u => K * max (u - s x) 0 with hP
  have adm : Admissible Phi := by
    refine ⟨?_, fun x _ u _ => mul_nonneg K0.le (le_max_right _ _), fun a b _ => ?_⟩
    · exact (continuous_const.mul ((continuous_snd.sub (sc.comp continuous_fst)).max
        continuous_const)).continuousOn
    · refine ⟨K.toNNReal, fun x _ => LipschitzOnWith.of_dist_le_mul (fun p _ q _ => ?_)⟩
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K K0.le]
      simp only [hP]
      rw [← mul_sub, abs_mul, abs_of_pos K0]
      refine mul_le_mul_of_nonneg_left ?_ K0.le
      refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
      congr 1; ring
  -- every motion: antitone, and the force never exceeds rho * m * u0
  have anti : ∀ m ∈ M, ∀ u0 X : ℝ, ∀ v, Motion Phi m u0 X v → AntitoneOn v (Icc 0 X) := by
    intro m hm u0 X v mv
    have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (mv.ode x hx).continuousWithinAt)
      (fun x hx => (mv.ode x (interior_subset hx)).mono interior_subset) (fun x _ => ?_)
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg K0.le (le_max_right _ _)) m0.le)
  have key : ∀ m ∈ M, ∀ u0 ∈ Icc lam 1, ∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v →
      v X - s X ≤ rho * m * u0 / K := by
    intro m hm u0 hu X hX v mv
    have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    have u00 : 0 < u0 := lt_of_lt_of_le l0 hu.1
    refine le_of_forall_gt_imp_ge_of_dense (fun B hB => ?_)
    have B0 : 0 < B := lt_trans (div_pos (mul_pos (mul_pos r0 m0) u00) K0) hB
    have hc : ContinuousOn v (Icc 0 X) := fun x hx => (mv.ode x hx).continuousWithinAt
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => v x - s x)
      (f' := fun x => -(Phi x (v x) / m) - -(rho * max (s x) lam)) (a := 0) (b := X)
      (hc.sub sc.continuousOn) (fun x hx => ?_) (B := fun _ => B) (B' := fun _ => 0) ?_
      continuousOn_const (fun x _ => (hasDerivAt_const x B).hasDerivWithinAt)
      (fun x hx eq => ?_) (right_mem_Icc.mpr hX.1)
    · exact ((mv.ode x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)).sub (sd x).hasDerivWithinAt
    · have : s 0 = 1 := by
        simp only [hs, roof, ← hL, mul_zero, if_pos L0, neg_zero, exp_zero]
      show v 0 - s 0 ≤ B
      rw [mv.init, this]; linarith [hu.2]
    · have xI := Ico_subset_Icc_self hx
      have vu : v x ≤ u0 := mv.init ▸ anti m hm u0 X v mv (left_mem_Icc.mpr hX.1) xI hx.1
      have mx : max (s x) lam ≤ u0 := max_le (by linarith) hu.1
      have P : Phi x (v x) = K * B := by
        simp only [hP]; rw [eq, max_eq_left B0.le]
      rw [P]
      have : rho * m * u0 < K * B := by
        rw [div_lt_iff₀ K0] at hB; linarith
      have h1 : rho * u0 < K * B / m := by rw [lt_div_iff₀ m0]; linarith
      have h2 := mul_le_mul_of_nonneg_left mx r0.le
      linarith
  refine ⟨Phi, adm, ⟨fun m hm u0 hu X hX v mv => ?_, fun m hm u0 hu v mv => ?_⟩,
    fun m hm u0 u00 => ?_⟩
  · have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    have u00 : 0 < u0 := lt_of_lt_of_le l0 hu.1
    have a := key m hm u0 hu X hX v mv
    rw [le_div_iff₀ K0] at a
    show K * max (v X - s X) 0 ≤ rho * m * u0
    rw [mul_max_of_nonneg _ _ K0.le, mul_zero]
    exact max_le (by linarith) (mul_nonneg (mul_nonneg r0.le m0.le) u00.le)
  · have a := key m hm u0 hu 1 (right_mem_Icc.mpr zero_le_one) v mv
    have b : rho * m * u0 / K ≤ lam * (eps - e) := by
      rw [div_le_iff₀ K0, hK]
      have : lam * (eps - e) * (rho * R / (lam * (eps - e))) = rho * R := by
        rw [mul_div_cancel₀ _ le0.ne']
      rw [this]
      have m0 : 0 ≤ m := (lt_of_lt_of_le one_pos (hM.one_le m hm)).le
      calc rho * m * u0 ≤ rho * m * 1 := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg r0.le m0)
        _ ≤ rho * R := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hM.le_max m hm) r0.le
    have c : lam * eps ≤ u0 * eps := mul_le_mul_of_nonneg_right hu.1 (by linarith)
    rw [s1] at a
    linarith
  · have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    -- solve with the force truncated at u0, then show the truncation is inactive
    set f : ℝ → ℝ → ℝ := fun t v => -(K * max (min v u0 - s t) 0 / m) with hf
    have fb : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, |f t v| ≤ K * u0 / m := by
      intro t ht v
      have a : 0 ≤ max (min v u0 - s t) 0 := le_max_right _ _
      have b : max (min v u0 - s t) 0 ≤ u0 :=
        max_le (by linarith [min_le_right v u0, spos t ht.2]) u00.le
      simp only [hf]
      rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg K0.le a) m0.le)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b K0.le) m0.le
    have C0 : 0 ≤ K * u0 / m := div_nonneg (mul_nonneg K0.le u00.le) m0.le
    have hpl : IsPicardLindelof f (tmin := 0) (tmax := 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩ u0
        (K * u0 / m).toNNReal 0 (K * u0 / m).toNNReal (K / m).toNNReal := by
      refine ⟨fun t _ => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
      · refine LipschitzOnWith.of_dist_le_mul (fun a _ b _ => ?_)
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg K0.le m0.le)]
        have : f t a - f t b
            = -(K / m * (max (min a u0 - s t) 0 - max (min b u0 - s t) 0)) := by
          simp only [hf]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos (div_pos K0 m0)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg K0.le m0.le)
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have : min a u0 - s t - (min b u0 - s t) = min a u0 - min b u0 := by ring
        rw [this]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
      · exact ((continuous_const.mul ((continuous_const.sub sc).max continuous_const)).div_const
          m).neg.continuousOn
      · rw [Real.norm_eq_abs, Real.coe_toNNReal _ C0]; exact fb t ht x
      · simp [Real.coe_toNNReal _ C0]
    obtain ⟨v, v0, hv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have v0' : v 0 = u0 := v0
    have vc : ContinuousOn v (Icc 0 1) := fun x hx => (hv x hx).continuousWithinAt
    have va : AntitoneOn v (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) vc
        (fun x hx => (hv x (interior_subset hx)).mono interior_subset) (fun x _ => ?_)
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg K0.le (le_max_right _ _)) m0.le)
    have vle : ∀ x ∈ Icc (0:ℝ) 1, v x ≤ u0 := fun x hx =>
      v0' ▸ va (left_mem_Icc.mpr zero_le_one) hx hx.1
    set c := min u0 (s 1) with hc
    have c0 : 0 < c := lt_min u00 (spos 1 le_rfl)
    have vge : ∀ x ∈ Icc (0:ℝ) 1, c ≤ v x := by
      intro x hx
      by_contra hn
      push Not at hn
      let S := Icc 0 x ∩ v ⁻¹' Ici c
      have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
      have Scl : IsClosed S := (vc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have Sne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr hx.1, by
        show c ≤ v 0
        rw [v0']; exact min_le_left _ _⟩⟩
      have Sbd : BddAbove S := ⟨x, fun t ht => ht.1.2⟩
      set a := sSup S with ha
      have aS : a ∈ S := Scl.csSup_mem Sne Sbd
      have ax : a < x := lt_of_le_of_ne aS.1.2 (fun eq => by
        have : c ≤ v a := aS.2
        rw [eq] at this; linarith)
      have after : ∀ t ∈ Ioc a x, v t < c := by
        intro t ht
        by_contra hn'
        push Not at hn'
        have : t ∈ S := ⟨⟨aS.1.1.trans ht.1.le, ht.2⟩, hn'⟩
        exact absurd (le_csSup Sbd this) (not_le.mpr ht.1)
      have asub : Icc a x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc aS.1.1 hx.2
      have vac : v a ≤ c := by
        have : (𝓝[Ioc a x] a).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT ax]; infer_instance
        exact le_of_tendsto (((vc a (asub (left_mem_Icc.mpr ax.le))).mono
          (Ioc_subset_Icc_self.trans asub)))
          (eventually_nhdsWithin_of_forall (fun t ht => (after t ht).le))
      have flat := constant_of_has_deriv_right_zero (f := v) (a := a) (b := x) (vc.mono asub)
        (fun t ht => by
          have tI := asub (Ico_subset_Icc_self ht)
          have vt : v t ≤ c := by
            rcases eq_or_lt_of_le ht.1 with eq | lt
            · rw [← eq]; exact vac
            · exact (after t ⟨lt, ht.2.le⟩).le
          have vs : min (v t) u0 - s t ≤ 0 := by
            have : c ≤ s t := (min_le_right _ _).trans (santi tI.2)
            linarith [min_le_left (v t) u0]
          have d := (hv t tI).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨tI.1, ht.2.trans_le hx.2⟩)
          have z : f t (v t) = 0 := by
            simp only [hf, max_eq_right vs, mul_zero, zero_div, neg_zero]
          rwa [z] at d) x (right_mem_Icc.mpr ax.le)
      have : c ≤ v a := aS.2
      linarith
    refine ⟨v, v0', fun x hx => lt_of_lt_of_le c0 (vge x hx), fun x hx => ?_⟩
    have d := hv x hx
    have e' : f x (v x) = -(Phi x (v x) / m) := by
      simp only [hf, hP, min_eq_left (vle x hx)]
    rwa [e'] at d

end ImpactCore
