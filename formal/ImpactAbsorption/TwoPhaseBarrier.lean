import ImpactAbsorption.OverlapBarrier

/-!
# The two-phase barrier argument for `lam < 1`
-/

namespace ImpactCore

open Real Set Filter Topology

variable {M : Set ℝ} {R lam rho : ℝ} {h : ℝ → ℝ → ℝ} {Γ : ℝ → ℝ}

/-- As `Device`, but `lam < 1` replaces `lam * R ≤ 1`. -/
structure Device2 (M : Set ℝ) (R lam rho : ℝ) (h : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) : Prop where
  lam_pos : 0 < lam
  lam_lt : lam < 1
  rho_pos : 0 < rho
  cont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 1 ×ˢ Ioi 0)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, ∀ u > 0, 0 ≤ h x u
  Γ_zero : Γ 0 = lam
  Γ_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < Γ x
  Γ_ode : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt Γ (-(h x (Γ x) * Γ x / R)) (Icc 0 1) x
  motion : ∀ mu ∈ M, ∀ x1 ∈ Icc (0:ℝ) 1, ∀ u1 : ℝ, ∃ v : ℝ → ℝ, v x1 = u1 ∧ ∀ s ∈ Icc 0 x1,
    HasDerivWithinAt v (-(h s (min (max (v s) (Γ s)) 1) * min (max (v s) (Γ s)) 1 / mu))
      (Icc 0 x1) s
  limit : ∀ m ∈ M, ∀ x1 ∈ Icc (0:ℝ) 1, ∀ v : ℝ → ℝ,
    (∀ s ∈ Icc 0 x1, 0 < v s) →
    (∀ s ∈ Icc 0 x1, HasDerivWithinAt v (-(h s (v s) * v s / m)) (Icc 0 x1) s) →
    v 0 ∈ Icc lam 1 → h x1 (v x1) * v x1 ≤ rho * m * v 0

lemma Γ_le_lam2 (hM : Masses M R) (D : Device2 M R lam rho h Γ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Γ x ≤ lam := by
  have hR : 0 < R := lt_of_lt_of_le one_pos (hM.one_le R hM.max_mem)
  have hc : ContinuousOn Γ (Icc 0 1) := fun y hy => (D.Γ_ode y hy).continuousWithinAt
  have : AntitoneOn Γ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun y => -(h y (Γ y) * Γ y / R))
      (fun y hy => (D.Γ_ode y (interior_subset hy)).mono interior_subset) (fun y hy => ?_)
    have hy' := interior_subset hy
    have := D.nonneg y hy' _ (D.Γ_pos y hy')
    have := D.Γ_pos y hy'
    have : 0 ≤ h y (Γ y) * Γ y / R := by positivity
    linarith
  have := this (left_mem_Icc.mpr zero_le_one) hx hx.1
  rwa [D.Γ_zero] at this

/-- One back-path: strictly below the upper edge at `x0`, given the band inequality before `x0`. -/
lemma back2 (hM : Masses M R) (D : Device2 M R lam rho h Γ) {r x0 u X : ℝ} {tau : ℝ → ℝ} (X1 : X ≤ 1)
    (tau0 : tau 0 = 0)
    (htau : ∀ x ∈ Icc (0:ℝ) X, HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x)
    (hx0X : x0 ∈ Icc (0:ℝ) X)
    (hQ : ∀ s ∈ Icc (0:ℝ) X, s < x0 → ∀ w ∈ Icc (Γ s) (G M (tau s))⁻¹, h s w < r * G M (tau s))
    (hlo : Γ x0 < u) (hhi : u < (G M (tau x0))⁻¹) :
    h x0 u ≤ rho * G M (tau x0) := by
  have hx0 : x0 ∈ Icc (0:ℝ) 1 := ⟨hx0X.1, hx0X.2.trans X1⟩
  have subX : Icc 0 x0 ⊆ Icc (0:ℝ) X := Icc_subset_Icc_right hx0X.2
  set t := tau x0 with ht
  obtain ⟨mu, hmu, emu⟩ := exists_min hM t
  have mu1 : 1 ≤ mu := hM.one_le mu hmu
  have mu0 : 0 < mu := by linarith
  have muR : mu ≤ R := hM.le_max mu hmu
  have Gt0 := G_pos hM t
  have sub : Icc 0 x0 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx0.2
  obtain ⟨v, vx0, vode⟩ := D.motion mu hmu x0 hx0 u
  have vc : ContinuousOn v (Icc 0 x0) := fun s hs => (vode s hs).continuousWithinAt
  have Γc : ContinuousOn Γ (Icc 0 x0) := fun s hs => ((D.Γ_ode s (sub hs)).continuousWithinAt).mono sub
  have u0 : 0 < u := lt_trans (D.Γ_pos x0 hx0) hlo
  have Γ1 : ∀ s ∈ Icc (0:ℝ) 1, Γ s ≤ 1 := fun s hs => by
    exact (Γ_le_lam2 hM D hs).trans D.lam_lt.le
  -- the back-path stays above Γ, being the lighter body
  have above : ∀ s ∈ Icc 0 x0, Γ s ≤ v s := by
    intro a ha
    by_contra hc
    push Not at hc
    let S := Icc a x0 ∩ {s | Γ s ≤ v s}
    have sa : Icc a x0 ⊆ Icc 0 x0 := Icc_subset_Icc_left ha.1
    have Scl : IsClosed S := by
      have := isClosed_Icc.isClosed_le (Γc.mono sa) (vc.mono sa)
      exact this
    have Sne : S.Nonempty := ⟨x0, ⟨right_mem_Icc.mpr ha.2, by
      show Γ x0 ≤ v x0
      rw [vx0]; exact hlo.le⟩⟩
    have Sbd : BddBelow S := ⟨a, fun s hs => hs.1.1⟩
    set b := sInf S with hb
    have bS : b ∈ S := Scl.csInf_mem Sne Sbd
    have below : ∀ s ∈ Ico a b, v s < Γ s := by
      intro s hs
      by_contra hn
      push Not at hn
      have : s ∈ S := ⟨⟨hs.1, hs.2.le.trans bS.1.2⟩, hn⟩
      exact absurd (csInf_le Sbd this) (not_le.mpr hs.2)
    have ab : Icc a b ⊆ Icc 0 x0 := Icc_subset_Icc ha.1 bS.1.2
    have anti : AntitoneOn (fun s => v s - Γ s) (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        ((vc.mono ab).sub (Γc.mono ab))
        (f' := fun s => -(h s (min (max (v s) (Γ s)) 1) * min (max (v s) (Γ s)) 1 / mu)
          - -(h s (Γ s) * Γ s / R)) (fun s hs => ?_) (fun s hs => ?_)
      · have s0 := ab (interior_subset hs)
        exact ((vode s s0).mono (interior_subset.trans ab)).sub
          ((D.Γ_ode s (sub s0)).mono (interior_subset.trans (ab.trans sub)))
      · rw [interior_Icc] at hs
        have s0 := sub (ab (Ioo_subset_Icc_self hs))
        have lt := below s ⟨hs.1.le, hs.2⟩
        have e : min (max (v s) (Γ s)) 1 = Γ s := by
          rw [max_eq_right lt.le, min_eq_left (Γ1 s s0)]
        rw [e]
        have n := D.nonneg s s0 _ (D.Γ_pos s s0)
        have p := D.Γ_pos s s0
        have : h s (Γ s) * Γ s / R ≤ h s (Γ s) * Γ s / mu :=
          div_le_div_of_nonneg_left (mul_nonneg n p.le) mu0 muR
        linarith
    have ab' : a ≤ b := bS.1.1
    have := anti (left_mem_Icc.mpr ab') (right_mem_Icc.mpr ab') ab'
    have hbv : Γ b ≤ v b := bS.2
    simp only at this
    linarith
  have vpos : ∀ s ∈ Icc 0 x0, 0 < v s := fun s hs => lt_of_lt_of_le (D.Γ_pos s (sub hs)) (above s hs)
  let w := fun s => log (v s) + log (G M t) - (t - tau s) / mu
  have wc : ContinuousOn w (Icc 0 x0) := by
    refine ((vc.log (fun s hs => (vpos s hs).ne')).add continuousOn_const).sub ?_
    exact (continuousOn_const.sub
      (fun s hs => (htau s (subX hs)).1.continuousAt.continuousWithinAt)).div_const _
  have wx0 : w x0 < 0 := by
    have : log u < log (G M t)⁻¹ := log_lt_log u0 hhi
    rw [log_inv] at this
    simp only [w, ← ht, sub_self, zero_div, sub_zero, vx0]
    linarith
  -- below the barrier the path is in the band
  have inband : ∀ s ∈ Icc 0 x0, w s ≤ 0 → v s ≤ (G M (tau s))⁻¹ := by
    intro s hs hw
    have Gs0 := G_pos hM (tau s)
    have bp : G M (tau s) * exp ((t - tau s) / mu) ≤ G M t := by
      calc G M (tau s) * exp ((t - tau s) / mu)
          ≤ (mu * exp (tau s / mu)) * exp ((t - tau s) / mu) :=
            mul_le_mul_of_nonneg_right (G_le hM hmu _) (exp_pos _).le
        _ = G M t := by rw [emu, mul_assoc, ← exp_add]; congr 2; ring
    have lbp := log_le_log (mul_pos Gs0 (exp_pos _)) bp
    rw [log_mul Gs0.ne' (exp_pos _).ne', log_exp] at lbp
    have : log (v s) ≤ log (G M (tau s))⁻¹ := by
      rw [log_inv]; simp only [w] at hw; linarith
    exact (log_le_log_iff (vpos s hs) (inv_pos.mpr Gs0)).mp this
  have wd : ∀ s ∈ Icc 0 x0, s < x0 → w s ≤ 0 →
      ∃ d > 0, HasDerivWithinAt w d (Icc 0 x0) s := by
    intro s hs hsx hw
    have vb := inband s hs hw
    have v1 : v s ≤ 1 := vb.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau s (subX hs)).2))
    have e : min (max (v s) (Γ s)) 1 = v s := by
      rw [max_eq_left (above s hs), min_eq_left v1]
    have hh := hQ s (subX hs) hsx (v s) ⟨above s hs, vb⟩
    have d1 := (vode s hs).log (vpos s hs).ne'
    rw [e] at d1
    have d2 := (((htau s (subX hs)).1.hasDerivWithinAt (s := Icc 0 x0)).const_sub t).div_const mu
    have d := (d1.add_const (log (G M t))).sub d2
    refine ⟨_, ?_, d⟩
    have vne := (vpos s hs).ne'
    have : -(h s (v s) * v s / mu) / v s - -(r * G M (tau s)) / mu
        = (r * G M (tau s) - h s (v s)) / mu := by
      field_simp
      ring
    rw [this]; exact div_pos (by linarith) mu0
  have wneg : ∀ s ∈ Icc 0 x0, w s < 0 := by
    intro a ha
    by_contra hc
    push Not at hc
    let S := Icc 0 x0 ∩ w ⁻¹' Ici 0
    have Scl : IsClosed S := wc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have Sbd : BddAbove S := ⟨x0, fun s hs => hs.1.2⟩
    set b := sSup S with hb
    have bS : b ∈ S := Scl.csSup_mem ⟨a, ha, hc⟩ Sbd
    have bx : b < x0 := lt_of_le_of_ne bS.1.2 (fun e => by
      have : 0 ≤ w b := bS.2
      rw [e] at this; linarith)
    have after : ∀ s ∈ Ioc b x0, w s < 0 := by
      intro s hs
      by_contra hn
      push Not at hn
      have : s ∈ S := ⟨⟨bS.1.1.trans hs.1.le, hs.2⟩, hn⟩
      exact absurd (le_csSup Sbd this) (not_le.mpr hs.1)
    have wb : w b = 0 := by
      have h1 : 0 ≤ w b := bS.2
      refine le_antisymm ?_ h1
      by_contra hp
      push Not at hp
      obtain ⟨c, hc1, hc2⟩ := intermediate_value_Ioo' bS.1.2 (wc.mono (Icc_subset_Icc_left bS.1.1))
        (show (0:ℝ) ∈ Ioo (w x0) (w b) from ⟨wx0, hp⟩)
      have := after c ⟨hc1.1, hc1.2.le⟩
      linarith
    obtain ⟨d, dpos, dw⟩ := wd b bS.1 bx wb.le
    have dw' : HasDerivWithinAt w d (Ioi b) b :=
      (dw.mono (Icc_subset_Icc_left bS.1.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT bx)
    have sl := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi)).mp dw'
    have ev : ∀ᶠ s in 𝓝[>] b, 0 < slope w b s := sl.eventually (lt_mem_nhds dpos)
    obtain ⟨s, hs1, hs2⟩ := (ev.and (Ioc_mem_nhdsGT bx)).exists
    rw [slope_def_field, wb, sub_zero] at hs1
    have : 0 < w s := by
      have := mul_pos hs1 (sub_pos.mpr hs2.1)
      rwa [div_mul_cancel₀ _ (sub_pos.mpr hs2.1).ne'] at this
    linarith [after s hs2]
  have wmono : MonotoneOn w (Icc 0 x0) := by
    have key : ∀ s ∈ interior (Icc 0 x0), ∃ d > 0, HasDerivWithinAt w d (Icc 0 x0) s := by
      intro s hs
      rw [interior_Icc] at hs
      exact wd s (Ioo_subset_Icc_self hs) hs.2 (wneg s (Ioo_subset_Icc_self hs)).le
    choose! d dpos hd using key
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) wc
      (fun s hs => (hd s hs).mono interior_subset) (fun s hs => (dpos s hs).le)
  have i0 : (0:ℝ) ∈ Icc 0 x0 := left_mem_Icc.mpr hx0.1
  have ix : x0 ∈ Icc 0 x0 := right_mem_Icc.mpr hx0.1
  -- the arrival
  have v0le : v 0 ≤ u * exp (t / mu) := by
    have := wmono i0 ix hx0.1
    simp only [w, ← ht, sub_self, zero_div, sub_zero, vx0, tau0] at this
    have l : log (v 0) ≤ log (u * exp (t / mu)) := by
      rw [log_mul u0.ne' (exp_pos _).ne', log_exp]; linarith
    exact (log_le_log_iff (vpos 0 i0) (mul_pos u0 (exp_pos _))).mp l
  have v0ge : lam ≤ v 0 := by have := above 0 i0; rwa [D.Γ_zero] at this
  have v01 : v 0 ≤ 1 := by
    have := inband 0 i0 (wneg 0 i0).le
    exact this.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau 0 (subX i0)).2))
  have motion_true : ∀ s ∈ Icc 0 x0,
      HasDerivWithinAt v (-(h s (v s) * v s / mu)) (Icc 0 x0) s := by
    intro s hs
    have v1 : v s ≤ 1 :=
      (inband s hs (wneg s hs).le).trans (inv_le_one_of_one_le₀ (one_le_G hM (htau s (subX hs)).2))
    have e : min (max (v s) (Γ s)) 1 = v s := by
      rw [max_eq_left (above s hs), min_eq_left v1]
    have := vode s hs
    rwa [e] at this
  have lim := D.limit mu hmu x0 hx0 v vpos motion_true ⟨v0ge, v01⟩
  rw [vx0] at lim
  have : h x0 u * u ≤ (rho * G M t) * u := by
    refine lim.trans ?_
    rw [emu]
    have := mul_le_mul_of_nonneg_left v0le (mul_nonneg D.rho_pos.le mu0.le)
    calc rho * mu * v 0 ≤ rho * mu * (u * exp (t / mu)) := this
      _ = rho * (mu * exp (t / mu)) * u := by ring
  exact le_of_mul_le_mul_right this u0

/-- Minimisers are nondecreasing. -/
lemma min_mono (hM : Masses M R) {T1 T2 m1 m2 : ℝ} (hT : T1 < T2) (h1 : m1 ∈ M) (h2 : m2 ∈ M)
    (e1 : G M T1 = m1 * exp (T1 / m1)) (e2 : G M T2 = m2 * exp (T2 / m2)) : m1 ≤ m2 := by
  have p1 : 0 < m1 := lt_of_lt_of_le one_pos (hM.one_le m1 h1)
  have p2 : 0 < m2 := lt_of_lt_of_le one_pos (hM.one_le m2 h2)
  have a : m1 * exp (T1 / m1) ≤ m2 * exp (T1 / m2) := e1 ▸ G_le hM h2 T1
  have b : m2 * exp (T2 / m2) ≤ m1 * exp (T2 / m1) := e2 ▸ G_le hM h1 T2
  have key : ∀ m T : ℝ, 0 < m → log (m * exp (T / m)) = log m + T / m := by
    intro m T hm
    rw [log_mul hm.ne' (exp_pos _).ne', log_exp]
  have a' := log_le_log (mul_pos p1 (exp_pos _)) a
  have b' := log_le_log (mul_pos p2 (exp_pos _)) b
  rw [key _ _ p1, key _ _ p2] at a' b'
  have c : (T2 - T1) * (1 / m2 - 1 / m1) ≤ 0 := by
    have : (T2 - T1) * (1 / m2 - 1 / m1)
        = (T2 / m2 - T1 / m2) - (T2 / m1 - T1 / m1) := by ring
    rw [this]; linarith
  have d : 1 / m2 - 1 / m1 ≤ 0 := by
    by_contra hc
    exact absurd c (not_le.mpr (mul_pos (sub_pos.mpr hT) (not_le.mp hc)))
  exact (one_div_le_one_div p2 p1).mp (by linarith)

/-- Two-phase lower bound. -/
theorem two_phase (hM : Masses M R) (D : Device2 M R lam rho h Γ) {T1 eps : ℝ} (T10 : 0 ≤ T1) (h1M : (1:ℝ) ∈ M)
    (hT1 : G M T1 = exp (T1 / R) / lam) (heps : eps < exp (-T1 / R))
    (stop : Γ 1 ≤ eps * lam) : Θ M T1 + exp (-T1 / R) - eps ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have lam0 := D.lam_pos
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨mu1, hmu1, emu1⟩ := exists_min hM T1
  have m11 : 1 ≤ mu1 := hM.one_le mu1 hmu1
  have m10 : 0 < mu1 := by linarith
  have m1R : mu1 ≤ R := hM.le_max mu1 hmu1
  -- lam * mu1 ≤ 1
  have lm : lam * mu1 ≤ 1 := by
    have h1 : mu1 * exp (T1 / R) ≤ exp (T1 / R) / lam := by
      rw [← hT1, emu1]
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (div_le_div_of_nonneg_left T10 m10 m1R)) m10.le
    rw [le_div_iff₀ lam0] at h1
    have h2 : (lam * mu1) * exp (T1 / R) ≤ 1 * exp (T1 / R) := by nlinarith
    exact le_of_mul_le_mul_right h2 (exp_pos _)
  -- minimisers below T1 are at most mu1
  have muLe : ∀ t ≤ T1, ∃ mu ∈ M, G M t = mu * exp (t / mu) ∧ mu ≤ mu1 := by
    intro t ht
    rcases eq_or_lt_of_le ht with e | lt
    · exact ⟨mu1, hmu1, e ▸ emu1, le_rfl⟩
    · obtain ⟨mu, hmu, em⟩ := exists_min hM t
      exact ⟨mu, hmu, em, min_mono hM lt hmu hmu1 em emu1⟩
  -- the light-side inequality lam e^{-t/R} ≤ 1/G(t)
  have low : ∀ t ≤ T1, lam * exp (-t / R) ≤ (G M t)⁻¹ := by
    intro t ht
    have h1 : G M t ≤ exp (t / R) / lam := by
      calc G M t ≤ mu1 * exp (t / mu1) := G_le hM hmu1 t
        _ = mu1 * exp (T1 / mu1) * exp ((t - T1) / mu1) := by
              rw [mul_assoc, ← exp_add]; congr 2; ring
        _ ≤ mu1 * exp (T1 / mu1) * exp ((t - T1) / R) := by
              refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
                (mul_nonneg m10.le (exp_pos _).le)
              have := div_le_div_of_nonneg_left (show 0 ≤ T1 - t by linarith) m10 m1R
              have a : (t - T1) / mu1 = -((T1 - t) / mu1) := by ring
              have b : (t - T1) / R = -((T1 - t) / R) := by ring
              rw [a, b]; linarith
        _ = exp (t / R) / lam := by
              rw [← emu1, hT1, div_mul_eq_mul_div, ← exp_add]; congr 2; ring
    have Gt := G_pos hM t
    rw [le_div_iff₀ lam0] at h1
    rw [← one_div, le_div_iff₀ Gt, neg_div, exp_neg]
    have := exp_pos (t / R)
    have e : lam * (exp (t / R))⁻¹ * G M t = (G M t * lam) / exp (t / R) := by
      rw [div_eq_mul_inv]; ring
    rw [e, div_le_one this]; exact h1
  have mono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ M 0 = 0 := by simp [Θ]
  have G01 : G M 0 ≤ 1 := by simpa using G_le hM h1M 0
  have T1pos : 0 < T1 := by
    refine lt_of_le_of_ne T10 (fun e => ?_)
    have q : G M 0 = 1 / lam := by rw [e, hT1, ← e]; simp
    rw [q, div_le_one lam0] at G01
    linarith [D.lam_lt]
  have I0 : 0 < Θ M T1 := h0 ▸ mono T1pos
  have ΓC : ContinuousOn Γ (Icc 0 1) := fun y hy => (D.Γ_ode y hy).continuousWithinAt
  -- it suffices to bound every r > rho
  refine le_of_forall_gt_imp_ge_of_dense (fun r hr => ?_)
  have r0 : 0 < r := D.rho_pos.trans hr
  set X := min 1 (Θ M T1 / r) with hX
  have X0 : 0 < X := lt_min one_pos (div_pos I0 r0)
  have X1 : X ≤ 1 := min_le_left _ _
  have rX : r * X ≤ Θ M T1 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (Θ M T1 / r)) r0.le
    rwa [mul_div_cancel₀ _ r0.ne'] at this
  have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right X1
  obtain ⟨tau1, t10, ht1⟩ := exists_tau hM (mul_pos r0 X0) (by linarith : (0:ℝ) ≤ T1 + 1)
    (lt_of_le_of_lt rX (mono (by linarith)))
  set tau : ℝ → ℝ := fun x => tau1 (x / X) with htaud
  have tau0 : tau 0 = 0 := by simp [htaud, t10]
  have scale : ∀ x ∈ Icc (0:ℝ) X, x / X ∈ Icc (0:ℝ) 1 := fun x hx =>
    ⟨div_nonneg hx.1 X0.le, (div_le_one X0).mpr hx.2⟩
  have htau : ∀ x ∈ Icc (0:ℝ) X, HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x := by
    intro x hx
    have a := ht1 _ (scale x hx)
    refine ⟨?_, a.2.1⟩
    have d := a.1.comp x ((hasDerivAt_id x).div_const X)
    refine d.congr_deriv ?_
    simp only [htaud]; field_simp
  have Θtau : ∀ x ∈ Icc (0:ℝ) X, Θ M (tau x) = r * x := by
    intro x hx
    have d : ∀ y ∈ Icc (0:ℝ) X, HasDerivAt (fun y => Θ M (tau y) - r * y) 0 y := by
      intro y hy
      have := ((Θ_deriv hM (tau y)).comp y (htau y hy).1).sub ((hasDerivAt_id y).const_mul r)
      refine this.congr_deriv ?_
      have := (G_pos hM (tau y)).ne'
      field_simp
      ring
    have := constant_of_has_deriv_right_zero (f := fun y => Θ M (tau y) - r * y) (a := 0) (b := X)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx
    simp only [tau0, h0, mul_zero, sub_zero] at this
    linarith
  have tauT : ∀ x ∈ Icc (0:ℝ) X, tau x ≤ T1 := fun x hx => by
    refine mono.le_iff_le.mp ?_
    rw [Θtau x hx]
    exact (mul_le_mul_of_nonneg_left hx.2 r0.le).trans rX
  have tc : ContinuousOn tau (Icc 0 X) := fun y hy => (htau y hy).1.continuousAt.continuousWithinAt
  have Gc : ContinuousOn (fun x => G M (tau x)) (Icc 0 X) := (G_cont hM).comp_continuousOn tc
  have ΓcX : ContinuousOn Γ (Icc 0 X) := ΓC.mono sub
  -- peak limit on Γ itself
  have lamA : lam ∈ Icc lam 1 := ⟨le_rfl, D.lam_lt.le⟩
  have onΓ : ∀ x ∈ Icc (0:ℝ) 1, h x (Γ x) * Γ x ≤ rho * R * lam := by
    intro x hx
    have s : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
    have := D.limit R hM.max_mem x hx Γ (fun y hy => D.Γ_pos y (s hy))
      (fun y hy => (D.Γ_ode y (s hy)).mono s) (by rw [D.Γ_zero]; exact lamA)
    rwa [D.Γ_zero] at this
  -- band inequality on [0,X]
  have Q : ∀ x ∈ Icc (0:ℝ) X, ∀ u ∈ Icc (Γ x) (G M (tau x))⁻¹, h x u < r * G M (tau x) := by
    by_contra hc
    push Not at hc
    obtain ⟨x2, hx2, u2, hu2, hbad2⟩ := hc
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) ΓC
    set c := Γ y with hcd
    have c0 : 0 < c := D.Γ_pos y hy
    have hc : ∀ x ∈ Icc (0:ℝ) 1, c ≤ Γ x := fun x hx => hmin hx
    let K : Set (ℝ × ℝ) := Icc (0:ℝ) X ×ˢ Icc c 1
    let B := {p : ℝ × ℝ | p ∈ K ∧ Γ p.1 ≤ p.2 ∧ p.2 ≤ (G M (tau p.1))⁻¹ ∧
      r * G M (tau p.1) ≤ h p.1 p.2}
    have Kcpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have fstK : MapsTo Prod.fst K (Icc (0:ℝ) X) := fun p hp => hp.1
    have Bcl : IsClosed B := by
      have s1 : IsClosed {p ∈ K | Γ p.1 ≤ p.2} :=
        Kcpt.isClosed.isClosed_le (ΓcX.comp continuousOn_fst fstK) continuousOn_snd
      have s2 : IsClosed {p ∈ K | p.2 ≤ (G M (tau p.1))⁻¹} :=
        Kcpt.isClosed.isClosed_le continuousOn_snd
          ((Gc.inv₀ (fun x _ => (G_pos hM _).ne')).comp continuousOn_fst fstK)
      have s3 : IsClosed {p ∈ K | r * G M (tau p.1) ≤ h p.1 p.2} := by
        refine Kcpt.isClosed.isClosed_le ((continuousOn_const.mul Gc).comp continuousOn_fst fstK) ?_
        exact D.cont.mono (fun p (hp : p ∈ Icc (0:ℝ) X ×ˢ Icc c 1) =>
          ⟨sub hp.1, lt_of_lt_of_le c0 hp.2.1⟩)
      have : B = {p ∈ K | Γ p.1 ≤ p.2} ∩ {p ∈ K | p.2 ≤ (G M (tau p.1))⁻¹}
          ∩ {p ∈ K | r * G M (tau p.1) ≤ h p.1 p.2} := by
        ext p; simp only [B, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [this]; exact (s1.inter s2).inter s3
    have Bcpt : IsCompact B := Kcpt.of_isClosed_subset Bcl (fun p hp => hp.1)
    have inB : ∀ x ∈ Icc (0:ℝ) X, ∀ u ∈ Icc (Γ x) (G M (tau x))⁻¹, r * G M (tau x) ≤ h x u →
        (x, u) ∈ B := by
      intro x hx u hu hb
      have u1 : u ≤ 1 := hu.2.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau x hx).2))
      exact ⟨⟨hx, (hc x (sub hx)).trans hu.1, u1⟩, hu.1, hu.2, hb⟩
    obtain ⟨p, pB, pmin⟩ := Bcpt.exists_isMinOn ⟨_, inB x2 hx2 u2 hu2 hbad2⟩ continuousOn_fst
    obtain ⟨⟨x0K, _⟩, plo, phi, pbad⟩ := pB
    set x0 := p.1 with hx0d
    set u := p.2 with hud
    have x01 := sub x0K
    have before : ∀ s ∈ Icc (0:ℝ) X, s < x0 → ∀ w ∈ Icc (Γ s) (G M (tau s))⁻¹,
        h s w < r * G M (tau s) := by
      intro s hs hsx w hw
      by_contra hn
      push Not at hn
      exact absurd (pmin (inB s hs w hw hn)) (not_le.mpr hsx)
    have Gx := G_pos hM (tau x0)
    have hcw : ∀ x ∈ Icc (0:ℝ) 1, ContinuousOn (fun w => h x w) (Ioi 0) := fun x hx =>
      D.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hx, hw⟩)
    -- on Γ, at band points strictly inside, the sharp bound holds
    have onedge : ∀ x ∈ Icc (0:ℝ) X, x ≤ x0 → Γ x < (G M (tau x))⁻¹ →
        h x (Γ x) ≤ rho * G M (tau x) := by
      intro x hx xx0 lt
      have u0 := D.Γ_pos x (sub hx)
      have cl : ∀ w ∈ Ioo (Γ x) (G M (tau x))⁻¹, h x w ≤ rho * G M (tau x) := fun w hw =>
        back2 hM D X1 tau0 htau hx (fun s hs hsx => before s hs (hsx.trans_le xx0)) hw.1 hw.2
      have ca : ContinuousAt (fun w => h x w) (Γ x) := (hcw x (sub hx)).continuousAt (Ioi_mem_nhds u0)
      have : (𝓝[Ioo (Γ x) (G M (tau x))⁻¹] (Γ x)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT lt]; infer_instance
      exact le_of_tendsto (ca.continuousWithinAt (s := Ioo (Γ x) (G M (tau x))⁻¹))
        (eventually_nhdsWithin_of_forall cl)
    have le : h x0 u ≤ rho * G M (tau x0) := by
      rcases eq_or_lt_of_le plo with e | lt
      swap
      · have u0 : 0 < u := lt_trans (D.Γ_pos x0 x01) lt
        have cl : ∀ w ∈ Ioo (Γ x0) u, h x0 w ≤ rho * G M (tau x0) := fun w hw =>
          back2 hM D X1 tau0 htau x0K before hw.1 (lt_of_lt_of_le hw.2 phi)
        have ca : ContinuousAt (fun w => h x0 w) u := (hcw x0 x01).continuousAt (Ioi_mem_nhds u0)
        have : (𝓝[Ioo (Γ x0) u] u).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT lt]; infer_instance
        exact le_of_tendsto (ca.continuousWithinAt (s := Ioo (Γ x0) u))
          (eventually_nhdsWithin_of_forall cl)
      rw [← e]
      rcases eq_or_lt_of_le (e ▸ phi : Γ x0 ≤ (G M (tau x0))⁻¹) with eq | lt
      swap
      · exact onedge x0 x0K le_rfl lt
      -- Γ touches the edge at x0: it was strictly inside before (no re-entry)
      have sub0 : Icc 0 x0 ⊆ Icc (0:ℝ) X := Icc_subset_Icc_right x0K.2
      set d : ℝ → ℝ := fun x => log (Γ x) + log (G M (tau x)) with hd
      have dc : ContinuousOn d (Icc 0 x0) :=
        ((ΓcX.mono sub0).log (fun s hs => (D.Γ_pos s (sub (sub0 hs))).ne')).add
          ((Gc.mono sub0).log (fun s _ => (G_pos hM _).ne'))
      set e1 : ℝ → ℝ := fun x => log (Γ x) + tau x / mu1 with he1
      have inc : ∀ a ∈ Icc 0 x0, ∀ b ∈ Icc 0 x0, a ≤ b → e1 b - e1 a ≤ d b - d a := by
        intro a ha b hb ab
        have tm : tau a ≤ tau b := by
          refine mono.le_iff_le.mp ?_
          rw [Θtau a (sub0 ha), Θtau b (sub0 hb)]
          exact mul_le_mul_of_nonneg_left ab r0.le
        obtain ⟨mu, hmu, em, mle⟩ := muLe (tau b) (tauT b (sub0 hb))
        have mu0 : 0 < mu := lt_of_lt_of_le one_pos (hM.one_le mu hmu)
        have g : G M (tau a) * exp ((tau b - tau a) / mu) ≤ G M (tau b) := by
          calc G M (tau a) * exp ((tau b - tau a) / mu)
              ≤ (mu * exp (tau a / mu)) * exp ((tau b - tau a) / mu) :=
                mul_le_mul_of_nonneg_right (G_le hM hmu _) (exp_pos _).le
            _ = G M (tau b) := by rw [em, mul_assoc, ← exp_add]; congr 2; ring
        have lg := log_le_log (mul_pos (G_pos hM _) (exp_pos _)) g
        rw [log_mul (G_pos hM _).ne' (exp_pos _).ne', log_exp] at lg
        have q := div_le_div_of_nonneg_left (sub_nonneg.mpr tm) mu0 mle
        have q2 : (tau b - tau a) / mu1 = tau b / mu1 - tau a / mu1 := by ring
        simp only [hd, he1]; linarith
      have ed : ∀ c ∈ Icc 0 x0, d c = 0 →
          ∃ D' > 0, HasDerivWithinAt e1 D' (Icc 0 x0) c := by
        intro c hc hdc
        have c1 := sub (sub0 hc)
        have pΓ := D.Γ_pos c c1
        have Gc0 := G_pos hM (tau c)
        have edge : Γ c = (G M (tau c))⁻¹ := by
          have : log (Γ c) = log (G M (tau c))⁻¹ := by
            rw [log_inv]; simp only [hd] at hdc; linarith
          exact log_injOn_pos pΓ (inv_pos.mpr Gc0) this
        have d1 := ((D.Γ_ode c c1).mono (sub0.trans sub)).log pΓ.ne'
        have d2 := ((htau c (sub0 hc)).1.hasDerivWithinAt (s := Icc 0 x0)).div_const mu1
        refine ⟨_, ?_, d1.add d2⟩
        have a := onΓ c c1
        have hb : h c (Γ c) ≤ rho * R * lam * G M (tau c) := by
          rw [edge] at a ⊢
          rwa [← div_eq_mul_inv, div_le_iff₀ Gc0] at a
        have e2 : -(h c (Γ c) * Γ c / R) / Γ c + r * G M (tau c) / mu1
            = r * G M (tau c) / mu1 - h c (Γ c) / R := by
          have := pΓ.ne'
          field_simp
          ring
        rw [e2]
        refine sub_pos.mpr ?_
        rw [div_lt_div_iff₀ R0 m10]
        calc h c (Γ c) * mu1 ≤ rho * R * lam * G M (tau c) * mu1 :=
              mul_le_mul_of_nonneg_right hb m10.le
          _ = (rho * G M (tau c) * R) * (lam * mu1) := by ring
          _ ≤ (rho * G M (tau c) * R) * 1 :=
              mul_le_mul_of_nonneg_left lm (by have := D.rho_pos; positivity)
          _ < r * G M (tau c) * R := by
              rw [mul_one]
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr Gc0) R0
      have d0 : d 0 < 0 := by
        have : d 0 = log lam + log (G M 0) := by simp only [hd, D.Γ_zero, tau0]
        rw [this]
        have := log_neg lam0 D.lam_lt
        have := log_nonpos (G_pos hM 0).le G01
        linarith
      have dx0 : d x0 = 0 := by
        simp only [hd]; rw [eq, log_inv]; ring
      have strict : ∀ x ∈ Ico 0 x0, d x < 0 := by
        intro a ha
        by_contra hn
        push Not at hn
        have aI : a ∈ Icc 0 x0 := Ico_subset_Icc_self ha
        obtain ⟨c, hc, dc0⟩ := intermediate_value_Icc ha.1 (dc.mono (Icc_subset_Icc_right aI.2))
          (show (0:ℝ) ∈ Icc (d 0) (d a) from ⟨d0.le, hn⟩)
        have cI : c ∈ Icc 0 x0 := ⟨hc.1, hc.2.trans aI.2⟩
        have cx : c < x0 := lt_of_le_of_lt hc.2 ha.2
        -- d > 0 just right of c
        obtain ⟨D', D0, dw⟩ := ed c cI dc0
        have dw' : HasDerivWithinAt e1 D' (Ioi c) c :=
          (dw.mono (Icc_subset_Icc_left cI.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT cx)
        have sl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp dw'
        have ev : ∀ᶠ s in 𝓝[>] c, 0 < slope e1 c s := sl.eventually (lt_mem_nhds D0)
        obtain ⟨c', hs1, hs2⟩ := (ev.and (Ioo_mem_nhdsGT cx)).exists
        have c'I : c' ∈ Icc 0 x0 := ⟨cI.1.trans hs2.1.le, hs2.2.le⟩
        have dpos : 0 < d c' := by
          rw [slope_def_field] at hs1
          have q := mul_pos hs1 (sub_pos.mpr hs2.1)
          rw [div_mul_cancel₀ _ (sub_pos.mpr hs2.1).ne'] at q
          have := inc c cI c' c'I hs2.1.le
          linarith
        -- first zero after c'
        have s2 : Icc c' x0 ⊆ Icc 0 x0 := Icc_subset_Icc_left c'I.1
        let Z := Icc c' x0 ∩ d ⁻¹' Iic 0
        have Zcl : IsClosed Z := (dc.mono s2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have Zne : Z.Nonempty := ⟨x0, ⟨right_mem_Icc.mpr hs2.2.le, dx0.le⟩⟩
        have Zbd : BddBelow Z := ⟨c', fun s hs => hs.1.1⟩
        set z := sInf Z with hz
        have zZ : z ∈ Z := Zcl.csInf_mem Zne Zbd
        have zpos : c' < z := lt_of_le_of_ne zZ.1.1 (fun e => by
          have q : d z ≤ 0 := zZ.2
          rw [← e] at q; linarith)
        have beforez : ∀ s ∈ Ico c' z, 0 < d s := by
          intro s hs
          by_contra hn'
          push Not at hn'
          have : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans zZ.1.2⟩, hn'⟩
          exact absurd (csInf_le Zbd this) (not_le.mpr hs.2)
        have zI : z ∈ Icc 0 x0 := s2 zZ.1
        have dz : d z = 0 := by
          refine le_antisymm zZ.2 ?_
          by_contra hn'
          push Not at hn'
          obtain ⟨y, hy, dy⟩ := intermediate_value_Ioo' zpos.le
            (dc.mono (Icc_subset_Icc c'I.1 zI.2)) (show (0:ℝ) ∈ Ioo (d z) (d c') from ⟨hn', dpos⟩)
          have := beforez y ⟨hy.1.le, hy.2⟩
          linarith
        obtain ⟨D2, D20, dw2⟩ := ed z zI dz
        have dw2' : HasDerivWithinAt e1 D2 (Iio z) z :=
          (dw2.mono (Icc_subset_Icc_right zI.2)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsLT (lt_of_le_of_lt c'I.1 zpos))
        have sl2 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp dw2'
        have ev2 : ∀ᶠ s in 𝓝[<] z, 0 < slope e1 z s := sl2.eventually (lt_mem_nhds D20)
        obtain ⟨y, ys1, ys2⟩ := (ev2.and (Ioo_mem_nhdsLT zpos)).exists
        have yI : y ∈ Icc 0 x0 := ⟨c'I.1.trans ys2.1.le, ys2.2.le.trans zI.2⟩
        have dy := beforez y ⟨ys2.1.le, ys2.2⟩
        rw [slope_def_field] at ys1
        have q := mul_neg_of_pos_of_neg ys1 (sub_neg.mpr ys2.2)
        rw [div_mul_cancel₀ _ (sub_neg.mpr ys2.2).ne] at q
        have := inc y yI z zI ys2.2.le
        linarith
      have inside : ∀ x ∈ Ico 0 x0, h x (Γ x) ≤ rho * G M (tau x) := by
        intro x hx
        have xX := sub0 (Ico_subset_Icc_self hx)
        refine onedge x xX hx.2.le ?_
        have q := strict x hx
        have pΓ := D.Γ_pos x (sub xX)
        refine (log_lt_log_iff pΓ (inv_pos.mpr (G_pos hM _))).mp ?_
        rw [log_inv]; simp only [hd] at q; linarith
      have x00 : 0 < x0 := by
        refine lt_of_le_of_ne x0K.1 (fun e => ?_)
        rw [← e] at dx0; linarith
      have : (𝓝[Ico 0 x0] x0).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT x00]; infer_instance
      have s01 : Ico 0 x0 ⊆ Icc (0:ℝ) 1 := Ico_subset_Icc_self.trans (sub0.trans sub)
      have lhs : ContinuousWithinAt (fun x => h x (Γ x)) (Ico 0 x0) x0 := by
        have a : ContinuousWithinAt (fun x => (x, Γ x)) (Ico 0 x0) x0 :=
          continuousWithinAt_id.prodMk ((ΓC x0 x01).mono s01)
        have b := D.cont (x0, Γ x0) ⟨x01, D.Γ_pos x0 x01⟩
        exact ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => h p.1 p.2) (f := fun x => (x, Γ x))
          b a (fun x hx => ⟨s01 hx, D.Γ_pos x (s01 hx)⟩)
      have rhs : ContinuousWithinAt (fun x => rho * G M (tau x)) (Ico 0 x0) x0 :=
        continuousWithinAt_const.mul
          ((Gc x0 x0K).mono (Ico_subset_Icc_self.trans sub0))
      exact le_of_tendsto_of_tendsto lhs rhs (eventually_nhdsWithin_of_forall inside)
    have : rho * G M (tau x0) < r * G M (tau x0) := mul_lt_mul_of_pos_right hr Gx
    linarith
  -- comparison J ≤ tau
  set J := fun x => R * log (lam / Γ x) with hJ
  have Jd : ∀ x ∈ Icc (0:ℝ) X, HasDerivWithinAt J (h x (Γ x)) (Icc 0 X) x := by
    intro x hx
    have p := D.Γ_pos x (sub hx)
    have d := (((D.Γ_ode x (sub hx)).mono sub).log p.ne').const_sub (log lam) |>.const_mul R
    have e : R * -(-(h x (Γ x) * Γ x / R) / Γ x) = h x (Γ x) := by
      field_simp
    rw [e] at d
    refine d.congr (fun y hy => ?_) ?_
    · simp only [hJ]; rw [log_div D.lam_pos.ne' (D.Γ_pos y (sub hy)).ne']
    · simp only [hJ]; rw [log_div D.lam_pos.ne' p.ne']
  have XX : X ∈ Icc (0:ℝ) X := right_mem_Icc.mpr X0.le
  have Jle : J X ≤ tau X := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := J) (f' := fun x => h x (Γ x))
      (a := 0) (b := X) (fun y hy => (Jd y hy).continuousWithinAt) (fun y hy => ?_)
      (B := tau) (B' := fun y => r * G M (tau y)) ?_ tc
      (fun y hy => (htau y (Ico_subset_Icc_self hy)).1.hasDerivWithinAt) (fun y hy e => ?_) XX
    · exact (Jd y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    · simp [hJ, D.Γ_zero, D.lam_pos.ne', tau0]
    · have hy' := Ico_subset_Icc_self hy
      have p := D.Γ_pos y (sub hy')
      have Γeq : Γ y = lam * exp (-(tau y) / R) := by
        have : log (lam / Γ y) = tau y / R := by
          rw [eq_div_iff R0.ne', mul_comm]; exact e
        have h2 := congrArg exp this
        rw [exp_log (div_pos D.lam_pos p)] at h2
        rw [neg_div, exp_neg, ← h2]
        have := D.lam_pos.ne'
        field_simp
      have inb : Γ y ≤ (G M (tau y))⁻¹ := Γeq ▸ low _ (tauT y hy')
      exact Q y hy' (Γ y) ⟨le_rfl, inb⟩
  have ΓX : lam * exp (-T1 / R) ≤ Γ X := by
    have p := D.Γ_pos X (sub XX)
    have a : R * log (lam / Γ X) ≤ T1 := Jle.trans (tauT X XX)
    have b : log (lam / Γ X) ≤ T1 / R := by rw [le_div_iff₀ R0, mul_comm]; exact a
    have c := exp_le_exp.mpr b
    rw [exp_log (div_pos lam0 p), div_le_iff₀ p] at c
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]; exact c
  -- second phase: -Γ' ≤ rho lam
  have drop : Γ X - Γ 1 ≤ rho * lam * (1 - X) := by
    have mon : MonotoneOn (fun x => Γ x + rho * lam * x) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (ΓC.add (continuousOn_const.mul continuousOn_id))
        (f' := fun x => -(h x (Γ x) * Γ x / R) + rho * lam * 1)
        (fun x hx => ((D.Γ_ode x (interior_subset hx)).mono interior_subset).add
          (((hasDerivAt_id x).const_mul (rho * lam)).hasDerivWithinAt)) (fun x hx => ?_)
      have a := onΓ x (interior_subset hx)
      have : h x (Γ x) * Γ x / R ≤ rho * lam := by
        rw [div_le_iff₀ R0]; linarith
      linarith
    have := mon (sub XX) i1 X1
    simp only at this
    linarith
  have key : lam * (exp (-T1 / R) - eps) ≤ lam * (rho * (1 - X)) := by nlinarith
  have key2 := le_of_mul_le_mul_left key lam0
  rcases le_or_gt 1 (Θ M T1 / r) with c | c
  · have X1' : X = 1 := min_eq_left c
    rw [X1', sub_self, mul_zero] at key2
    linarith
  · have XI : X = Θ M T1 / r := min_eq_right c.le
    have rXI : r * X = Θ M T1 := by rw [XI, mul_div_cancel₀ _ r0.ne']
    have : rho * (1 - X) ≤ r * (1 - X) := mul_le_mul_of_nonneg_right hr.le (by linarith)
    linarith

end ImpactCore
