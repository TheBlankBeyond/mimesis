import ImpactAbsorption.EnergyOverlap

/-!
# Devices that may also push

`Phi` may be negative subject to `Phi ≥ -K u`; only deceleration is limited, `Phi ≤ rho * m * u0`.
-/

namespace ImpactCore

open Real Set Filter Topology

variable {M : Set ℝ} {R lam eps rho : ℝ} {Phi : ℝ → ℝ → ℝ}

structure AdmissibleS (Phi : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => Phi p.1 p.2) (Icc 0 1 ×ˢ Ioi 0)
  push : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ u > 0, -(K * u) ≤ Phi x u
  lip : ∀ a b : ℝ, 0 < a → ∃ K : NNReal, ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith K (Phi x) (Icc a b)

/-- Picard-Lindelöf for the equation of motion with `u` clamped to `[d, β s]`, data at any `t0`. -/
lemma clamped_solve (hP : AdmissibleS Phi) {d U X m u1 t0 : ℝ} {β : ℝ → ℝ} (d0 : 0 < d) (dU : d ≤ U)
    (X1 : X ≤ 1) (ht0 : t0 ∈ Icc 0 X) (m1 : 1 ≤ m) (βc : ContinuousOn β (Icc 0 X))
    (βb : ∀ s ∈ Icc 0 X, d ≤ β s ∧ β s ≤ U) :
    ∃ v : ℝ → ℝ, v t0 = u1 ∧ ∀ s ∈ Icc 0 X,
      HasDerivWithinAt v (-(Phi s (min (max (v s) d) (β s)) / m)) (Icc 0 X) s := by
  have m0 : 0 < m := by linarith
  have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right X1
  obtain ⟨K, hK⟩ := hP.lip d U d0
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc d U))
    |>.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => Phi p.1 p.2)
      (hP.cont.mono (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc d U) => ⟨hp.1, lt_of_lt_of_le d0 hp.2.1⟩))
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, d)
    ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr dU⟩)
  set cl : ℝ → ℝ → ℝ := fun s v => min (max v d) (β s) with hcl
  have clm : ∀ s ∈ Icc 0 X, ∀ v, cl s v ∈ Icc d U := fun s hs v =>
    ⟨le_min (le_max_right _ _) (βb s hs).1, (min_le_right _ _).trans (βb s hs).2⟩
  let f : ℝ → ℝ → ℝ := fun s v => -(Phi s (cl s v) / m)
  have hpl : IsPicardLindelof f (tmin := 0) (tmax := X) ⟨t0, ht0⟩ u1
      B.toNNReal 0 B.toNNReal K := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul (fun a _ b _ => ?_)
      have dd : |cl t a - cl t b| ≤ |a - b| := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
        exact abs_max_sub_max_le_abs _ _ _
      have l : |Phi t (cl t a) - Phi t (cl t b)| ≤ K * |cl t a - cl t b| := by
        have := (hK t (sub ht)).dist_le_mul _ (clm t ht a) _ (clm t ht b)
        simpa [Real.dist_eq] using this
      rw [Real.dist_eq, Real.dist_eq]
      have : f t a - f t b = -((Phi t (cl t a) - Phi t (cl t b)) / m) := by
        simp only [f]; ring
      rw [this, abs_neg, abs_div, abs_of_pos m0]
      exact (div_le_self (abs_nonneg _) m1).trans (l.trans (mul_le_mul_of_nonneg_left dd K.coe_nonneg))
    · have cc : ContinuousOn (fun s => cl s x) (Icc 0 X) :=
        continuous_min.comp_continuousOn (continuousOn_const.prodMk βc)
      have hc : ContinuousOn (fun s => Phi s (cl s x)) (Icc 0 X) :=
        hP.cont.comp (continuousOn_id.prodMk cc)
          (fun s hs => ⟨sub hs, lt_of_lt_of_le d0 (clm s hs x).1⟩)
      exact (hc.div_const m).neg
    · simp only [f]
      rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos m0, Real.coe_toNNReal B B0]
      refine (div_le_self (abs_nonneg _) m1).trans ?_
      simpa using hB (t, cl t x) ⟨sub ht, clm t ht x⟩
    · simp only [NNReal.coe_zero, sub_zero]
      refine mul_le_of_le_one_right (NNReal.coe_nonneg _) (max_le ?_ ?_)
      · change X - t0 ≤ 1
        linarith [ht0.1]
      · exact ht0.2.trans X1
  obtain ⟨v, v1, hv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨v, v1, hv⟩

/-- Step (i): every arrival has a motion that is followed until the end of the stroke or down to speed `d`,
ends below `eps u0`, and never exceeds `(rho+eps) u0`. Also `rho > 0`. -/
lemma follow (hM : Masses M R) (hP : AdmissibleS Phi) (hr : HasRatio M lam eps Phi rho)
    (lam0 : 0 < lam) (e0 : 0 < eps) (e1 : eps < 1) {m u0 d : ℝ} (hm : m ∈ M) (hu : u0 ∈ Icc lam 1)
    (d0 : 0 < d) (dle : d ≤ eps * lam) :
    0 < rho ∧ ∃ y ∈ Icc (0:ℝ) 1, ∃ v, Motion Phi m u0 y v ∧ v y ≤ eps * u0 ∧ (y = 1 ∨ v y = d) ∧
      ∀ s ∈ Icc 0 y, v s ≤ (rho + eps) * u0 := by
  have m1 := hM.one_le m hm
  have m0 : 0 < m := by linarith
  have u00 : 0 < u0 := lt_of_lt_of_le lam0 hu.1
  have du : d ≤ eps * u0 := dle.trans (mul_le_mul_of_nonneg_left hu.1 e0.le)
  have du0 : d < u0 := du.trans_lt (mul_lt_of_lt_one_left u00 e1)
  obtain ⟨K, K0, hK⟩ := hP.push
  set U := u0 * exp K + 1 with hU
  have u0U : u0 < U := by
    have : u0 * 1 ≤ u0 * exp K := mul_le_mul_of_nonneg_left (one_le_exp K0) u00.le
    linarith
  obtain ⟨v, v0, hv⟩ := clamped_solve hP (d := d) (U := U) (X := 1) (m := m) (u1 := u0) (t0 := 0)
    (β := fun _ => U) d0 (du0.trans u0U).le le_rfl (left_mem_Icc.mpr zero_le_one) m1
    continuousOn_const (fun _ _ => ⟨(du0.trans u0U).le, le_rfl⟩)
  have vc : ContinuousOn v (Icc 0 1) := fun x hx => (hv x hx).continuousWithinAt
  -- first time the speed reaches d, or the end
  have : ∃ y ∈ Icc (0:ℝ) 1, (∀ s ∈ Icc 0 y, d ≤ v s) ∧ (y = 1 ∨ v y = d) := by
    by_cases h : ∀ s ∈ Icc (0:ℝ) 1, d ≤ v s
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, h, Or.inl rfl⟩
    push Not at h
    obtain ⟨a, ha, va⟩ := h
    let S := Icc (0:ℝ) 1 ∩ v ⁻¹' Iic d
    have Scl : IsClosed S := vc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have Sne : S.Nonempty := ⟨a, ha, va.le⟩
    have Sbd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set y := sInf S with hy
    have yS : y ∈ S := Scl.csInf_mem Sne Sbd
    have y0 : 0 < y := lt_of_le_of_ne yS.1.1 (fun e => by
      have q : v y ≤ d := yS.2
      rw [← e, v0] at q; linarith)
    have before : ∀ s ∈ Ico 0 y, d < v s := by
      intro s hs
      by_contra hn
      push Not at hn
      have : s ∈ S := ⟨⟨hs.1, hs.2.le.trans yS.1.2⟩, hn⟩
      exact absurd (csInf_le Sbd this) (not_le.mpr hs.2)
    have vy : v y = d := by
      refine le_antisymm yS.2 ?_
      by_contra hn
      push Not at hn
      obtain ⟨z, hz, vz⟩ := intermediate_value_Ioo' y0.le (vc.mono (Icc_subset_Icc_right yS.1.2))
        (show d ∈ Ioo (v y) (v 0) from ⟨hn, v0 ▸ du0⟩)
      have := before z ⟨hz.1.le, hz.2⟩
      linarith
    refine ⟨y, yS.1, fun s hs => ?_, Or.inr vy⟩
    rcases eq_or_lt_of_le hs.2 with e | lt
    · rw [e, vy]
    · exact (before s ⟨hs.1, lt⟩).le
  obtain ⟨y, hy, vd, hend⟩ := this
  have sub : Icc 0 y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy.2
  have y0 : (0:ℝ) ∈ Icc 0 y := left_mem_Icc.mpr hy.1
  have vpos : ∀ s ∈ Icc 0 y, 0 < v s := fun s hs => d0.trans_le (vd s hs)
  have clle : ∀ s ∈ Icc 0 y, min (max (v s) d) U ≤ v s := fun s hs => by
    rw [max_eq_left (vd s hs)]; exact min_le_left _ _
  have clpos : ∀ s, 0 < min (max (v s) d) U := fun s =>
    lt_min (lt_of_lt_of_le d0 (le_max_right _ _)) (u00.trans u0U)
  -- growth bound, so the upper clamp never acts
  have grow : ∀ s ∈ Icc 0 y, v s ≤ u0 * exp K := by
    intro s hs
    have an : AntitoneOn (fun x => log (v x) - K * x) (Icc 0 y) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (((vc.mono sub).log (fun x hx => (vpos x hx).ne')).sub (continuousOn_const.mul continuousOn_id))
        (f' := fun x => -(Phi x (min (max (v x) d) U) / m) / v x - K * 1)
        (fun x hx => ((((hv x (sub (interior_subset hx))).mono sub).log
          (vpos x (interior_subset hx)).ne').sub
          (((hasDerivAt_id x).const_mul K).hasDerivWithinAt)).mono interior_subset)
        (fun x hx => ?_)
      have xI := interior_subset hx
      have p := vpos x xI
      have a := hK x (sub xI) _ (clpos x)
      have b := mul_le_mul_of_nonneg_left (clle x xI) K0
      have c : -(Phi x (min (max (v x) d) U) / m) ≤ K * v x := by
        rw [← neg_div, div_le_iff₀ m0]
        have : K * v x * 1 ≤ K * v x * m := mul_le_mul_of_nonneg_left m1 (mul_nonneg K0 p.le)
        linarith
      have : -(Phi x (min (max (v x) d) U) / m) / v x ≤ K := (div_le_iff₀ p).mpr c
      linarith
    have := an y0 hs hs.1
    simp only [v0, mul_zero, sub_zero] at this
    have l : log (v s) ≤ log (u0 * exp K) := by
      rw [log_mul u00.ne' (exp_pos _).ne', log_exp]
      have : K * s ≤ K := mul_le_of_le_one_right K0 (hs.2.trans hy.2)
      linarith
    exact (log_le_log_iff (vpos s hs) (mul_pos u00 (exp_pos _))).mp l
  have mot : Motion Phi m u0 y v := by
    refine ⟨v0, vpos, fun s hs => ?_⟩
    have e : min (max (v s) d) U = v s := by
      rw [max_eq_left (vd s hs), min_eq_left]; linarith [grow s hs]
    have a := (hv s (sub hs)).mono sub
    rwa [e] at a
  have vy : v y ≤ eps * u0 := by
    rcases hend with e | e
    · subst e; exact hr.stop m hm u0 hu v mot
    · rw [e]; exact du
  have lim : ∀ s ∈ Icc 0 y, Phi s (v s) ≤ rho * m * u0 := by
    intro s hs
    have s1 : Icc 0 s ⊆ Icc 0 y := Icc_subset_Icc_right hs.2
    exact hr.limit m hm u0 hu s (sub hs) v ⟨v0, fun x hx => vpos x (s1 hx),
      fun x hx => (mot.ode x (s1 hx)).mono s1⟩
  have rate : MonotoneOn (fun x => v x + rho * u0 * x) (Icc 0 y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((vc.mono sub).add (continuousOn_const.mul continuousOn_id))
      (f' := fun x => -(Phi x (v x) / m) + rho * u0 * 1)
      (fun x hx => ((mot.ode x (interior_subset hx)).add
        (((hasDerivAt_id x).const_mul (rho * u0)).hasDerivWithinAt)).mono interior_subset)
      (fun x hx => ?_)
    have a := lim x (interior_subset hx)
    have : Phi x (v x) / m ≤ rho * u0 := by
      rw [div_le_iff₀ m0]; linarith
    linarith
  have rpos : 0 < rho := by
    by_contra hn
    push Not at hn
    have a := rate y0 (right_mem_Icc.mpr hy.1) hy.1
    simp only [v0, mul_zero, add_zero] at a
    have : rho * u0 * y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn u00.le) hy.1
    have b : eps * u0 < u0 := mul_lt_of_lt_one_left u00 e1
    linarith
  refine ⟨rpos, y, hy, v, mot, vy, hend, fun s hs => ?_⟩
  have a := rate hs (right_mem_Icc.mpr hy.1) hs.2
  simp only at a
  have : rho * u0 * (y - s) ≤ rho * u0 :=
    mul_le_of_le_one_right (mul_nonneg rpos.le u00.le) (by linarith [hs.1, hy.2])
  linarith

/-- Backward comparison (uniqueness): two motions of one body keep their order going back. -/
lemma order_back (hP : AdmissibleS Phi) {m a b z : ℝ} {v w : ℝ → ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hv : Motion Phi m a z v) (hw : Motion Phi m b z w) (le : v z ≤ w z) : a ≤ b := by
  by_contra hn
  push Not at hn
  have vc : ContinuousOn v (Icc 0 z) := fun x hx => (hv.ode x hx).continuousWithinAt
  have wc : ContinuousOn w (Icc 0 z) := fun x hx => (hw.ode x hx).continuousWithinAt
  obtain ⟨c, hc, e⟩ : ∃ c ∈ Icc 0 z, v c - w c = 0 :=
    intermediate_value_Icc' hz.1 (vc.sub wc) ⟨by simp only [Pi.sub_apply]; linarith,
      by simp only [Pi.sub_apply, hv.init, hw.init]; linarith⟩
  have ec : v c = w c := by linarith
  have sub : Icc 0 c ⊆ Icc 0 z := Icc_subset_Icc_right hc.2
  have sub1 : Icc 0 c ⊆ Icc (0:ℝ) 1 := sub.trans (Icc_subset_Icc_right hz.2)
  obtain ⟨p, hp, pmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc.1)
    ((vc.mono sub).inf (wc.mono sub))
  set lo := v p ⊓ w p with hlo
  have lo0 : 0 < lo := lt_min (hv.pos p (sub hp)) (hw.pos p (sub hp))
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn (vc.mono sub)
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn (wc.mono sub)
  obtain ⟨K, hK⟩ := hP.lip lo (max Bv Bw) lo0
  have lip : ∀ t ∈ Ioc 0 c, LipschitzOnWith (‖m⁻¹‖₊ * K) (fun u => -(Phi t u / m))
      (Icc lo (max Bv Bw)) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    have a := (hK t (sub1 (Ioc_subset_Icc_self ht))).dist_le_mul x hx y hy
    rw [Real.dist_eq] at a ⊢
    rw [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
    have : -(Phi t x / m) - -(Phi t y / m) = -(m⁻¹ * (Phi t x - Phi t y)) := by ring
    rw [this, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (by rwa [Real.dist_eq] at a) (abs_nonneg _)
  have left : ∀ (g : ℝ → ℝ) (g0 : ℝ), Motion Phi m g0 z g →
      ∀ t ∈ Ioc 0 c, HasDerivWithinAt g (-(Phi t (g t) / m)) (Iic t) t := by
    intro g g0 hg t ht
    have tz : t ∈ Icc 0 z := sub (Ioc_subset_Icc_self ht)
    exact (hg.ode t tz).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right tz.2))
  have mem : ∀ t ∈ Ioc 0 c, v t ∈ Icc lo (max Bv Bw) ∧ w t ∈ Icc lo (max Bv Bw) := by
    intro t ht
    have tI := Ioc_subset_Icc_self ht
    have a : lo ≤ v t ⊓ w t := pmin tI
    exact ⟨⟨a.trans (min_le_left _ _), ((le_abs_self _).trans (by simpa using hBv t tI)).trans
        (le_max_left _ _)⟩,
      ⟨a.trans (min_le_right _ _), ((le_abs_self _).trans (by simpa using hBw t tI)).trans
        (le_max_right _ _)⟩⟩
  have := ODE_solution_unique_of_mem_Icc_left (v := fun t u => -(Phi t u / m))
    (s := fun _ => Icc lo (max Bv Bw)) (f := v) (g := w) (a := 0) (b := c) lip
    (vc.mono sub) (left v a hv) (fun t ht => (mem t ht).1)
    (wc.mono sub) (left w b hw) (fun t ht => (mem t ht).2) ec
  have q := this (left_mem_Icc.mpr hc.1)
  rw [hv.init, hw.init] at q
  linarith

/-- Lower bound for devices that may also push. -/
theorem powered_bound (hM : Masses M R) (lam0 : 0 < lam) (lamR : lam * R ≤ 1) (e0 : 0 < eps)
    (e1 : eps < 1) (hP : AdmissibleS Phi) (hr : HasRatio M lam eps Phi rho) :
    Θ M (R * log (1 / max eps ((rho + eps) * R * lam))) ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have lam1 : lam ≤ 1 := by nlinarith
  have iR : (1/R) ∈ Icc lam 1 :=
    ⟨by rw [le_div_iff₀ R0]; exact lamR, by rw [div_le_one R0]; exact R1⟩
  have el : 0 < eps * lam := mul_pos e0 lam0
  have rpos : 0 < rho := (follow hM hP hr lam0 e0 e1 hM.max_mem iR el le_rfl).1
  set E := max eps ((rho + eps) * R * lam) with hE
  set N := R * log (1 / E) with hN
  have E0 : 0 < E := lt_of_lt_of_le e0 (le_max_left _ _)
  have mono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ M 0 = 0 := by simp [Θ]
  by_contra hc
  push Not at hc
  obtain ⟨r, r1, r2⟩ := exists_between hc
  have r0 : 0 < r := rpos.trans r1
  have N0 : 0 ≤ N := by
    have : Θ M 0 < Θ M N := by rw [h0]; exact rpos.trans hc
    exact (mono.lt_iff_lt.mp this).le
  obtain ⟨tau, tau0, ht⟩ := exists_tau hM r0 N0 r2
  have tc : ContinuousOn tau (Icc 0 1) := fun x hx => (ht x hx).1.continuousAt.continuousWithinAt
  have Gc : ContinuousOn (fun x => G M (tau x)) (Icc 0 1) := (G_cont hM).comp_continuousOn tc
  have Dc : ContinuousOn (fun x => (G M (tau x))⁻¹) (Icc 0 1) := Gc.inv₀ (fun x _ => (G_pos hM _).ne')
  have D1 : ∀ x ∈ Icc (0:ℝ) 1, (G M (tau x))⁻¹ ≤ 1 := fun x hx =>
    inv_le_one_of_one_le₀ (one_le_G hM (ht x hx).2.1)
  have tmono : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b → tau a ≤ tau b := by
    intro a ha b hb ab
    have m : MonotoneOn tau (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) tc
        (f' := fun x => r * G M (tau x))
        (fun x hx => (ht x (interior_subset hx)).1.hasDerivWithinAt)
        (fun x _ => (mul_pos r0 (G_pos hM _)).le)
    exact m ha hb ab
  set c := (rho + eps) * lam with hcdef
  have c0 : 0 < c := mul_pos (by linarith) lam0
  obtain ⟨K, K0, hK⟩ := hP.push
  set d := min (eps * lam) (c * exp (-K) / 2) with hd
  have d0 : 0 < d := lt_min el (by have := mul_pos c0 (exp_pos (-K)); linarith)
  have dle : d ≤ eps * lam := min_le_left _ _
  have dc : d < c * exp (-K) := lt_of_le_of_lt (min_le_right _ _)
    (by have := mul_pos c0 (exp_pos (-K)); linarith)
  have dc' : d < c := dc.trans_le (mul_le_of_le_one_right c0.le
    (by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)))
  -- band inequality on [c, 1/G(tau)]
  have Q : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc c (G M (tau x))⁻¹, Phi x k / k < r * G M (tau x) := by
    by_contra hbad
    push Not at hbad
    obtain ⟨x2, hx2, k2, hk2, b2⟩ := hbad
    let Kset : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc c 1
    let B := {p : ℝ × ℝ | p ∈ Kset ∧ p.2 ≤ (G M (tau p.1))⁻¹ ∧ r * G M (tau p.1) ≤ Phi p.1 p.2 / p.2}
    have Kc : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
    have fstK : MapsTo Prod.fst Kset (Icc (0:ℝ) 1) := fun p hp => hp.1
    have Bcl : IsClosed B := by
      have s2 : IsClosed {p ∈ Kset | p.2 ≤ (G M (tau p.1))⁻¹} :=
        Kc.isClosed.isClosed_le continuousOn_snd (Dc.comp continuousOn_fst fstK)
      have s3 : IsClosed {p ∈ Kset | r * G M (tau p.1) ≤ Phi p.1 p.2 / p.2} := by
        refine Kc.isClosed.isClosed_le ((continuousOn_const.mul Gc).comp continuousOn_fst fstK) ?_
        refine ContinuousOn.div (hP.cont.mono (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc c 1) =>
          ⟨hp.1, lt_of_lt_of_le c0 hp.2.1⟩)) continuousOn_snd ?_
        rintro p hp
        exact (lt_of_lt_of_le c0 hp.2.1).ne'
      have : B = {p ∈ Kset | p.2 ≤ (G M (tau p.1))⁻¹}
          ∩ {p ∈ Kset | r * G M (tau p.1) ≤ Phi p.1 p.2 / p.2} := by
        ext p; simp only [B, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [this]; exact s2.inter s3
    have Bc : IsCompact B := Kc.of_isClosed_subset Bcl (fun p hp => hp.1)
    have inB : ∀ x ∈ Icc (0:ℝ) 1, ∀ k ∈ Icc c (G M (tau x))⁻¹, r * G M (tau x) ≤ Phi x k / k →
        (x, k) ∈ B := fun x hx k hk hb =>
      ⟨⟨hx, hk.1, hk.2.trans (D1 x hx)⟩, hk.2, hb⟩
    obtain ⟨p, pB, pmin⟩ := Bc.exists_isMinOn ⟨_, inB x2 hx2 k2 hk2 b2⟩ continuousOn_fst
    obtain ⟨⟨x0I, kc, _⟩, kD, pbad⟩ := pB
    set x := p.1 with hxd
    set k := p.2 with hkd
    have before : ∀ s ∈ Icc (0:ℝ) 1, s < x → ∀ z ∈ Icc c (G M (tau s))⁻¹,
        Phi s z / z < r * G M (tau s) := by
      intro s hs hsx z hz
      by_contra hn
      push Not at hn
      exact absurd (pmin (inB s hs z hz hn)) (not_le.mpr hsx)
    -- back-path from (x,k)
    set t := tau x with htx
    obtain ⟨mu, hmu, emu⟩ := exists_min hM t
    have mu1 := hM.one_le mu hmu
    have mu0 : 0 < mu := by linarith
    have k0 : 0 < k := lt_of_lt_of_le c0 kc
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right x0I.2
    have xx : x ∈ Icc 0 x := right_mem_Icc.mpr x0I.1
    have k1 : k ≤ 1 := kD.trans (D1 x x0I)
    have βb : ∀ s ∈ Icc 0 x, d ≤ (G M (tau s))⁻¹ ∧ (G M (tau s))⁻¹ ≤ 1 := by
      intro s hs
      refine ⟨?_, D1 s (sub hs)⟩
      have g : G M (tau s) ≤ G M t := by
        have le : tau s ≤ t := tmono s (sub hs) x x0I hs.2
        obtain ⟨mm, hmm, em⟩ := exists_min hM t
        have mm0 : 0 < mm := lt_of_lt_of_le one_pos (hM.one_le mm hmm)
        refine (G_le hM hmm _).trans ?_
        rw [em]
        exact mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (div_le_div_of_nonneg_right le mm0.le)) mm0.le
      have := (inv_anti₀ (G_pos hM _) g)
      linarith
    obtain ⟨w, wx, wode⟩ := clamped_solve hP (d := d) (U := 1) (X := x) (m := mu) (u1 := k) (t0 := x)
      (β := fun s => (G M (tau s))⁻¹) d0 (by linarith) x0I.2 xx mu1 (Dc.mono sub) βb
    have wc : ContinuousOn w (Icc 0 x) := fun s hs => (wode s hs).continuousWithinAt
    set cl := fun s => min (max (w s) d) (G M (tau s))⁻¹ with hcl
    have clpos : ∀ s ∈ Icc 0 x, 0 < cl s := fun s hs =>
      lt_min (lt_of_lt_of_le d0 (le_max_right _ _)) (inv_pos.mpr (G_pos hM _))
    -- the path stays above the floor d
    have above : ∀ s ∈ Icc 0 x, d < w s := by
      intro a ha
      by_contra hn
      push Not at hn
      let S := Icc a x ∩ w ⁻¹' Iic d
      have sa : Icc a x ⊆ Icc 0 x := Icc_subset_Icc_left ha.1
      have Scl : IsClosed S := (wc.mono sa).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have Sbd : BddAbove S := ⟨x, fun s hs => hs.1.2⟩
      set b := sSup S with hb
      have bS : b ∈ S := Scl.csSup_mem ⟨a, ⟨le_rfl, ha.2⟩, hn⟩ Sbd
      have bx : Icc b x ⊆ Icc 0 x := Icc_subset_Icc_left (ha.1.trans bS.1.1)
      have dk : d < k := dc'.trans_le kc
      have ge : ∀ s ∈ Icc b x, d ≤ w s := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with e | lt
        · have : d ≤ w b := by
            by_contra hn'
            push Not at hn'
            obtain ⟨z, hz, wz⟩ := intermediate_value_Ioo bS.1.2 (wc.mono bx)
              (show d ∈ Ioo (w b) (w x) from ⟨hn', wx ▸ dk⟩)
            have : z ∈ S := ⟨⟨bS.1.1.trans hz.1.le, hz.2.le⟩, wz.le⟩
            exact absurd (le_csSup Sbd this) (not_le.mpr hz.1)
          rwa [← e]
        · by_contra hn'
          push Not at hn'
          have : s ∈ S := ⟨⟨bS.1.1.trans hs.1, hs.2⟩, hn'.le⟩
          exact absurd (le_csSup Sbd this) (not_le.mpr lt)
      have wpos : ∀ s ∈ Icc b x, 0 < w s := fun s hs => d0.trans_le (ge s hs)
      have an : AntitoneOn (fun s => log (w s) - K * s) (Icc b x) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (((wc.mono bx).log (fun s hs => (wpos s hs).ne')).sub
            (continuousOn_const.mul continuousOn_id))
          (f' := fun s => -(Phi s (cl s) / mu) / w s - K * 1)
          (fun s hs => ((((wode s (bx (interior_subset hs))).mono bx).log
            (wpos s (interior_subset hs)).ne').sub
            (((hasDerivAt_id s).const_mul K).hasDerivWithinAt)).mono interior_subset)
          (fun s hs => ?_)
        have sI := interior_subset hs
        have p := wpos s sI
        have q := hK s (sub (bx sI)) _ (clpos s (bx sI))
        have le : cl s ≤ w s := by
          simp only [hcl]; rw [max_eq_left (ge s sI)]; exact min_le_left _ _
        have b' := mul_le_mul_of_nonneg_left le K0
        have : -(Phi s (cl s) / mu) / w s ≤ K := by
          rw [div_le_iff₀ p, ← neg_div, div_le_iff₀ mu0]
          have : K * w s * 1 ≤ K * w s * mu := mul_le_mul_of_nonneg_left mu1 (mul_nonneg K0 p.le)
          linarith
        linarith
      have := an (left_mem_Icc.mpr bS.1.2) (right_mem_Icc.mpr bS.1.2) bS.1.2
      simp only [wx] at this
      have wb : w b ≤ d := bS.2
      have pb := wpos b (left_mem_Icc.mpr bS.1.2)
      have l : log (c * exp (-K)) ≤ log (w b) := by
        rw [log_mul c0.ne' (exp_pos _).ne', log_exp]
        have h1 := log_le_log c0 kc
        have h2 : K * (x - b) ≤ K :=
          mul_le_of_le_one_right K0 (by linarith [x0I.2, ha.1.trans bS.1.1])
        linarith
      have := (log_le_log_iff (mul_pos c0 (exp_pos _)) pb).mp l
      linarith
    have wpos : ∀ s ∈ Icc 0 x, 0 < w s := fun s hs => d0.trans (above s hs)
    -- barrier B = k e^{(t - tau)/mu}
    set g := fun s => log (w s) - log k - (t - tau s) / mu with hg
    have gc : ContinuousOn g (Icc 0 x) :=
      ((wc.log (fun s hs => (wpos s hs).ne')).sub continuousOn_const).sub
        ((continuousOn_const.sub (tc.mono sub)).div_const _)
    have gx : g x = 0 := by simp [hg, wx, ← htx]
    have Bfacts : ∀ s ∈ Icc 0 x, c ≤ k * exp ((t - tau s) / mu) ∧
        k * exp ((t - tau s) / mu) ≤ (G M (tau s))⁻¹ := by
      intro s hs
      have le : tau s ≤ t := tmono s (sub hs) x x0I hs.2
      refine ⟨kc.trans (le_mul_of_one_le_right k0.le
        (one_le_exp (div_nonneg (sub_nonneg.mpr le) mu0.le))), ?_⟩
      have Gs := G_pos hM (tau s)
      have bp : G M (tau s) * exp ((t - tau s) / mu) ≤ G M t := by
        calc G M (tau s) * exp ((t - tau s) / mu)
            ≤ (mu * exp (tau s / mu)) * exp ((t - tau s) / mu) :=
              mul_le_mul_of_nonneg_right (G_le hM hmu _) (exp_pos _).le
          _ = G M t := by rw [emu, mul_assoc, ← exp_add]; congr 2; ring
      have Gt := G_pos hM t
      have a : k * G M t ≤ 1 := by
        have := mul_le_mul_of_nonneg_right kD Gt.le
        rwa [inv_mul_cancel₀ Gt.ne'] at this
      rw [← one_div, le_div_iff₀ Gs]
      have := mul_le_mul_of_nonneg_left bp k0.le
      nlinarith
    have under : ∀ s ∈ Icc 0 x, g s ≤ 0 := by
      intro a ha
      by_contra hn
      push Not at hn
      let S := Icc a x ∩ g ⁻¹' Iic 0
      have sa : Icc a x ⊆ Icc 0 x := Icc_subset_Icc_left ha.1
      have Scl : IsClosed S := (gc.mono sa).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have Sbd : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
      set b := sInf S with hb
      have bS : b ∈ S := Scl.csInf_mem ⟨x, ⟨ha.2, le_rfl⟩, gx.le⟩ Sbd
      have ab : Icc a b ⊆ Icc 0 x := Icc_subset_Icc ha.1 bS.1.2
      have mon : MonotoneOn g (Icc a b) := by
        have key : ∀ s ∈ interior (Icc a b), ∃ D' ≥ 0, HasDerivWithinAt g D' (Icc a b) s := by
          intro s hs
          rw [interior_Icc] at hs
          have s0 := ab (Ioo_subset_Icc_self hs)
          have gs : 0 < g s := by
            by_contra hn'
            push Not at hn'
            have : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans bS.1.2⟩, hn'⟩
            exact absurd (csInf_le Sbd this) (not_le.mpr hs.2)
          have p := wpos s s0
          have big : k * exp ((t - tau s) / mu) < w s := by
            have : log (k * exp ((t - tau s) / mu)) < log (w s) := by
              rw [log_mul k0.ne' (exp_pos _).ne', log_exp]; simp only [hg] at gs; linarith
            exact (log_lt_log_iff (mul_pos k0 (exp_pos _)) p).mp this
          have B := Bfacts s s0
          have clm : cl s ∈ Icc c (G M (tau s))⁻¹ := by
            simp only [hcl]
            rw [max_eq_left (above s s0).le]
            exact ⟨le_min (B.1.trans big.le) (B.1.trans B.2), min_le_right _ _⟩
          have clw : cl s ≤ w s := by
            simp only [hcl]; rw [max_eq_left (above s s0).le]; exact min_le_left _ _
          have sx : s < x := hs.2.trans_le bS.1.2
          have q := before s (sub s0) sx (cl s) clm
          have d1 := ((wode s s0).mono ab).log p.ne'
          have d2 := (((ht s (sub s0)).1.hasDerivWithinAt (s := Icc a b)).const_sub t).div_const mu
          refine ⟨_, ?_, (d1.sub_const (log k)).sub d2⟩
          have cp := clpos s s0
          have rG : 0 < r * G M (tau s) := mul_pos r0 (G_pos hM _)
          have ineq : Phi s (cl s) / w s ≤ r * G M (tau s) := by
            rw [div_le_iff₀ p]
            rw [div_lt_iff₀ cp] at q
            exact q.le.trans (mul_le_mul_of_nonneg_left clw rG.le)
          have e : -(Phi s (cl s) / mu) / w s - -(r * G M (tau s)) / mu
              = (r * G M (tau s) - Phi s (cl s) / w s) / mu := by
            ring
          change 0 ≤ -(Phi s (cl s) / mu) / w s - -(r * G M (tau s)) / mu
          rw [e]; exact div_nonneg (by linarith) mu0.le
        choose! D' Dpos hD using key
        exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (gc.mono ab)
          (fun s hs => (hD s hs).mono interior_subset) (fun s hs => Dpos s hs)
      have := mon (left_mem_Icc.mpr bS.1.1) (right_mem_Icc.mpr bS.1.1) bS.1.1
      have gb : g b ≤ 0 := bS.2
      linarith
    have wB : ∀ s ∈ Icc 0 x, w s ≤ k * exp ((t - tau s) / mu) := by
      intro s hs
      have : log (w s) ≤ log (k * exp ((t - tau s) / mu)) := by
        rw [log_mul k0.ne' (exp_pos _).ne', log_exp]
        have := under s hs
        simp only [hg] at this; linarith
      exact (log_le_log_iff (wpos s hs) (mul_pos k0 (exp_pos _))).mp this
    have mot : Motion Phi mu (w 0) x w := by
      refine ⟨rfl, wpos, fun s hs => ?_⟩
      have e : min (max (w s) d) (G M (tau s))⁻¹ = w s := by
        rw [max_eq_left (above s hs).le, min_eq_left ((wB s hs).trans (Bfacts s hs).2)]
      have a := wode s hs
      rwa [e] at a
    have i0 : (0:ℝ) ∈ Icc 0 x := left_mem_Icc.mpr x0I.1
    have w0le : w 0 ≤ k * exp (t / mu) := by simpa [tau0] using wB 0 i0
    have w01 : w 0 ≤ 1 := ((wB 0 i0).trans (Bfacts 0 i0).2).trans (D1 0 (sub i0))
    -- the arrival is at least lam, by comparison with the body of the same mass from lam
    have w0ge : lam ≤ w 0 := by
      obtain ⟨q, hq, qmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr x0I.1) wc
      have q0 := wpos q hq
      obtain ⟨_, y, hy, v, mv, _, hend, vtop⟩ := follow hM hP hr lam0 e0 e1 hmu
        (show lam ∈ Icc lam 1 from ⟨le_rfl, lam1⟩) (d := min (eps * lam) (w q / 2))
        (lt_min el (by linarith)) (min_le_left _ _)
      set z := min x y with hz
      have zI : z ∈ Icc (0:ℝ) 1 := ⟨le_min x0I.1 hy.1, (min_le_left _ _).trans x0I.2⟩
      have zx : Icc 0 z ⊆ Icc 0 x := Icc_subset_Icc_right (min_le_left _ _)
      have zy : Icc 0 z ⊆ Icc 0 y := Icc_subset_Icc_right (min_le_right _ _)
      have mvz : Motion Phi mu lam z v :=
        ⟨mv.init, fun s hs => mv.pos s (zy hs), fun s hs => (mv.ode s (zy hs)).mono zy⟩
      have mwz : Motion Phi mu (w 0) z w :=
        ⟨rfl, fun s hs => wpos s (zx hs), fun s hs => (mot.ode s (zx hs)).mono zx⟩
      refine order_back hP zI mvz mwz ?_
      rcases le_or_gt x y with xy | yx
      · rw [show z = x from min_eq_left xy, wx]
        exact (vtop x ⟨x0I.1, xy⟩).trans kc
      · rw [show z = y from min_eq_right yx.le]
        rcases hend with e | e
        · linarith [x0I.2]
        · have a : w q ≤ w y := qmin ⟨hy.1, yx.le⟩
          have b := min_le_right (eps * lam) (w q / 2)
          rw [e]; linarith
    have lim := hr.limit mu hmu (w 0) ⟨w0ge, w01⟩ x x0I w mot
    rw [wx] at lim
    have : Phi x k / k ≤ rho * G M t := by
      rw [div_le_iff₀ k0]
      refine lim.trans ?_
      rw [emu]
      have := mul_le_mul_of_nonneg_left w0le (mul_nonneg rpos.le mu0.le)
      calc rho * mu * w 0 ≤ rho * mu * (k * exp (t / mu)) := this
        _ = rho * (mu * exp (t / mu)) * k := by ring
    have : rho * G M t < r * G M t := mul_lt_mul_of_pos_right r1 (G_pos hM _)
    linarith
  -- step (iv): follow the body (R, 1/R)
  obtain ⟨_, y, hy, v, mv, vy, _, _⟩ := follow hM hP hr lam0 e0 e1 hM.max_mem iR d0 dle
  have sub : Icc 0 y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy.2
  have vc : ContinuousOn v (Icc 0 y) := fun s hs => (mv.ode s hs).continuousWithinAt
  set J := fun s => R * log ((1/R) / v s) with hJ
  have iR0 : (0:ℝ) < 1/R := one_div_pos.mpr R0
  have Jd : ∀ s ∈ Icc 0 y, HasDerivWithinAt J (Phi s (v s) / v s) (Icc 0 y) s := by
    intro s hs
    have p := mv.pos s hs
    have a := ((mv.ode s hs).log p.ne').const_sub (log (1/R)) |>.const_mul R
    have e : R * -(-(Phi s (v s) / R) / v s) = Phi s (v s) / v s := by
      field_simp
    rw [e] at a
    refine a.congr (fun z hz => ?_) ?_
    · simp only [hJ]; rw [log_div iR0.ne' (mv.pos z hz).ne']
    · simp only [hJ]; rw [log_div iR0.ne' p.ne']
  have yy : y ∈ Icc 0 y := right_mem_Icc.mpr hy.1
  have low : ∀ s ∈ Icc (0:ℝ) 1, c < (1/R) * exp (-(tau s) / R) ∧ eps / R < (1/R) * exp (-(tau s) / R) := by
    intro s hs
    have a : E < exp (-(tau s) / R) := by
      have : exp (-N / R) = E := by
        have : -N / R = log E := by
          rw [hN, one_div, log_inv]; field_simp
        rw [this, exp_log E0]
      rw [← this]
      exact exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg (ht s hs).2.2) R0)
    have b : E / R < (1/R) * exp (-(tau s) / R) := by
      rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_right a R0
    refine ⟨lt_of_le_of_lt ?_ b, lt_of_le_of_lt (div_le_div_of_nonneg_right (le_max_left _ _) R0.le) b⟩
    rw [le_div_iff₀ R0]
    have : c * R = (rho + eps) * R * lam := by rw [hcdef]; ring
    rw [this]; exact le_max_right _ _
  have Jle : J y ≤ tau y := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := J) (f' := fun s => Phi s (v s) / v s)
      (a := 0) (b := y) (fun s hs => (Jd s hs).continuousWithinAt) (fun s hs => ?_)
      (B := tau) (B' := fun s => r * G M (tau s)) ?_ (tc.mono sub)
      (fun s hs => (ht s (sub (Ico_subset_Icc_self hs))).1.hasDerivWithinAt) (fun s hs e => ?_) yy
    · exact (Jd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    · have : J 0 = 0 := by
        simp only [hJ, mv.init]; rw [div_self iR0.ne', log_one, mul_zero]
      rw [this, tau0]
    · have sI := Ico_subset_Icc_self hs
      have p := mv.pos s sI
      have ve : v s = (1/R) * exp (-(tau s) / R) := by
        have : log ((1/R) / v s) = tau s / R := by
          rw [eq_div_iff R0.ne', mul_comm]; exact e
        have h2 := congrArg exp this
        rw [exp_log (div_pos iR0 p)] at h2
        rw [neg_div, exp_neg, ← h2]
        field_simp
      refine (ht s (sub sI)).1.deriv ▸ ?_
      rw [(ht s (sub sI)).1.deriv]
      refine Q s (sub sI) (v s) ⟨?_, ?_⟩
      · rw [ve]; exact (low s (sub sI)).1.le
      · have Gs := G_pos hM (tau s)
        rw [ve, ← one_div (G M (tau s)), le_div_iff₀ Gs, neg_div, exp_neg]
        have a := G_le hM hM.max_mem (tau s)
        have := exp_pos (tau s / R)
        have e2 : (1/R) * (exp (tau s / R))⁻¹ * G M (tau s) = G M (tau s) / (R * exp (tau s / R)) := by
          field_simp
        rw [e2, div_le_one (mul_pos R0 this)]; exact a
  have p := mv.pos y yy
  have vge : (1/R) * exp (-(tau y) / R) ≤ v y := by
    have a : R * log ((1/R) / v y) ≤ tau y := Jle
    have b : log ((1/R) / v y) ≤ tau y / R := by rw [le_div_iff₀ R0, mul_comm]; exact a
    have c' := exp_le_exp.mpr b
    rw [exp_log (div_pos iR0 p), div_le_iff₀ p] at c'
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]; exact c'
  have := (low y (sub yy)).2
  have e : eps * (1/R) = eps / R := by ring
  linarith

/-- Corollary with the passive optimum `I`: a powered device cannot go below `Θ(R log (1/eps_I))`. -/
theorem powered_bound_I (hM : Masses M R) (lam0 : 0 < lam) (lamR : lam * R ≤ 1) (e0 : 0 < eps)
    (e1 : eps < 1) (hP : AdmissibleS Phi) (hr : HasRatio M lam eps Phi rho) :
    Θ M (R * log (1 / max eps ((I M R eps + eps) * R * lam))) ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have mono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → Θ M (R * log (1 / b)) ≤ Θ M (R * log (1 / a)) := by
    intro a b a0 ab
    exact mono.monotone (mul_le_mul_of_nonneg_left
      (log_le_log (one_div_pos.mpr (a0.trans_le ab)) (one_div_le_one_div_of_le a0 ab)) R0.le)
  have E0 : ∀ z : ℝ, 0 < max eps z := fun z => lt_of_lt_of_le e0 (le_max_left _ _)
  rcases le_or_gt (I M R eps) rho with c | c
  · exact (key eps _ e0 (le_max_left _ _)).trans c
  · refine (key _ _ (E0 _) (max_le_max le_rfl ?_)).trans (powered_bound hM lam0 lamR e0 e1 hP hr)
    have : 0 ≤ R * lam := mul_nonneg R0.le lam0.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) R0.le) lam0.le

lemma Admissible.toS (h : Admissible Phi) : AdmissibleS Phi :=
  ⟨h.cont, ⟨0, le_rfl, fun x hx u hu => by simpa using h.nonneg x hx u hu⟩, h.lip⟩

/-- Once `(I+eps) R lam ≤ eps`, the passive optimum `I` is still the best ratio among powered devices. -/
theorem powered_no_gain (hM : Masses M R) (lam0 : 0 < lam) (e0 : 0 < eps) (e1 : eps < 1)
    (wide : (I M R eps + eps) * R * lam ≤ eps) :
    IsLeast {rho | ∃ Phi, AdmissibleS Phi ∧ HasRatio M lam eps Phi rho} (I M R eps) := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have mono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ M 0 = 0 := by simp [Θ]
  have I0 : 0 < I M R eps :=
    h0 ▸ mono (mul_pos R0 (log_pos (by rw [lt_div_iff₀ e0]; linarith)))
  have lamR : lam * R ≤ 1 := by
    have : (lam * R) * (I M R eps + eps) ≤ 1 * (I M R eps + eps) := by
      have : (lam * R) * (I M R eps + eps) = (I M R eps + eps) * R * lam := by ring
      linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have lam1 : lam ≤ 1 := by nlinarith
  constructor
  · obtain ⟨Phi, a, r⟩ := attained hM e0 e1
    exact ⟨Phi, a.toS, fun m hm u0 hu => (r m hm u0 (lt_of_lt_of_le lam0 hu.1)).1,
      fun m hm u0 hu => (r m hm u0 (lt_of_lt_of_le lam0 hu.1)).2.1⟩
  · rintro rho ⟨Phi, a, r⟩
    have := powered_bound_I hM lam0 lamR e0 e1 a r
    rwa [max_eq_left wide] at this

end ImpactCore
