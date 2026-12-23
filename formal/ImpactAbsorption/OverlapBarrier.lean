import Mathlib

/-!
# The barrier argument behind the energy-overlap lower bound

The barrier is the inverse of `Θ T = ∫₀ᵀ 1/G`, so no differential equation for it needs to be solved.
-/

namespace ImpactCore

open Real Set Filter Topology

variable (M : Set ℝ)

/-- `G T = inf over m in M of m * exp (T / m)`. -/
noncomputable def G (T : ℝ) : ℝ := sInf ((fun m => m * exp (T / m)) '' M)

structure Masses (M : Set ℝ) (R : ℝ) : Prop where
  cpt : IsCompact M
  one_le : ∀ m ∈ M, 1 ≤ m
  le_max : ∀ m ∈ M, m ≤ R
  max_mem : R ∈ M

variable {M} {R : ℝ}

lemma cont_on (hM : Masses M R) (T : ℝ) : ContinuousOn (fun m => m * exp (T / m)) M := by
  refine continuousOn_id.mul (continuous_exp.comp_continuousOn ?_)
  exact continuousOn_const.div continuousOn_id
    (fun m hm => (lt_of_lt_of_le one_pos (hM.one_le m hm)).ne')

lemma exists_min (hM : Masses M R) (T : ℝ) : ∃ mu ∈ M, G M T = mu * exp (T / mu) := by
  obtain ⟨mu, hmu, e, _⟩ := hM.cpt.exists_sInf_image_eq_and_le ⟨R, hM.max_mem⟩ (cont_on hM T)
  exact ⟨mu, hmu, e⟩

lemma G_le (hM : Masses M R) {m : ℝ} (hm : m ∈ M) (T : ℝ) : G M T ≤ m * exp (T / m) :=
  csInf_le (hM.cpt.bddBelow_image (cont_on hM T)) ⟨m, hm, rfl⟩

lemma G_pos (hM : Masses M R) (T : ℝ) : 0 < G M T := by
  obtain ⟨mu, hmu, e⟩ := exists_min hM T
  rw [e]; exact mul_pos (lt_of_lt_of_le one_pos (hM.one_le mu hmu)) (exp_pos _)

lemma one_le_G (hM : Masses M R) {T : ℝ} (hT : 0 ≤ T) : 1 ≤ G M T := by
  obtain ⟨mu, hmu, e⟩ := exists_min hM T
  have h1 := hM.one_le mu hmu
  rw [e]
  have : 1 ≤ exp (T / mu) := one_le_exp (div_nonneg hT (by linarith))
  nlinarith

lemma G_cont (hM : Masses M R) : Continuous (G M) := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM.cpt
  have hf : Continuous (fun p : ℝ × M => (p.2 : ℝ) * exp (p.1 / (p.2 : ℝ))) := by
    have h2 : Continuous (fun p : ℝ × M => (p.2 : ℝ)) := by fun_prop
    exact h2.mul (continuous_exp.comp (continuous_fst.div h2
      (fun p => (lt_of_lt_of_le one_pos (hM.one_le _ p.2.2)).ne')))
  have := (isCompact_univ (X := M)).continuous_sInf
    (f := fun T (m : M) => (m : ℝ) * exp (T / (m : ℝ))) hf
  refine this.congr (fun T => ?_)
  unfold G
  congr 1
  ext y
  simp

noncomputable def Θ (M : Set ℝ) (T : ℝ) : ℝ := ∫ s in (0:ℝ)..T, (G M s)⁻¹

lemma Θ_deriv (hM : Masses M R) (T : ℝ) : HasDerivAt (Θ M) (G M T)⁻¹ T := by
  have hc : Continuous (fun s => (G M s)⁻¹) := (G_cont hM).inv₀ (fun s => (G_pos hM s).ne')
  exact hc.integral_hasStrictDerivAt 0 T |>.hasDerivAt

/-- A barrier `tau' = r G(tau)`, `tau 0 = 0`, staying below `J1` on `[0,1]`. -/
lemma exists_tau (hM : Masses M R) {r J1 : ℝ} (hr : 0 < r) (hJ : 0 ≤ J1) (h : r < Θ M J1) :
    ∃ tau : ℝ → ℝ, tau 0 = 0 ∧ ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x ∧ tau x < J1 := by
  have hmono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have hcont : Continuous (Θ M) :=
    continuous_iff_continuousAt.mpr (fun t => (Θ_deriv hM t).continuousAt)
  have h0 : Θ M 0 = 0 := by simp [Θ]
  set g := Function.invFun (Θ M) with hg
  have left : ∀ t, g (Θ M t) = t := Function.leftInverse_invFun hmono.injective
  have hrange : IsOpen (range (Θ M)) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨t, rfl⟩
    have a : Θ M (t-1) < Θ M t := hmono (by linarith)
    have b : Θ M t < Θ M (t+1) := hmono (by linarith)
    refine mem_of_superset (Ioo_mem_nhds a b) (fun z hz => ?_)
    obtain ⟨s, _, e⟩ := intermediate_value_Icc (by linarith : t-1 ≤ t+1) hcont.continuousOn
      (Ioo_subset_Icc_self hz)
    exact ⟨s, e⟩
  have right : ∀ y ∈ range (Θ M), Θ M (g y) = y := fun y hy => Function.invFun_eq hy
  have gmono : StrictMonoOn g (range (Θ M)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [left, left]; exact hmono.lt_iff_lt.mp hab
  have gderiv : ∀ y ∈ range (Θ M), HasDerivAt g (G M (g y)) y := by
    intro y hy
    have gc : ContinuousAt g y := by
      refine gmono.continuousAt_of_image_mem_nhds (hrange.mem_nhds hy) ?_
      have : g '' range (Θ M) = univ :=
        eq_univ_of_forall (fun t => ⟨Θ M t, ⟨t, rfl⟩, left t⟩)
      rw [this]; exact univ_mem
    have := (Θ_deriv hM (g y)).of_local_left_inverse gc (inv_ne_zero (G_pos hM _).ne')
      (by filter_upwards [hrange.mem_nhds hy] with z hz using right z hz)
    simpa using this
  have mem : ∀ x ∈ Icc (0:ℝ) 1, r * x ∈ range (Θ M) := by
    intro x hx
    have a : 0 ≤ r * x := mul_nonneg hr.le hx.1
    have b : r * x ≤ Θ M J1 := le_trans (by nlinarith [hx.2]) h.le
    obtain ⟨s, _, e⟩ := intermediate_value_Icc hJ hcont.continuousOn (show r*x ∈ Icc (Θ M 0) (Θ M J1) by
      rw [h0]; exact ⟨a, b⟩)
    exact ⟨s, e⟩
  refine ⟨fun x => g (r * x), ?_, fun x hx => ?_⟩
  · simp only [mul_zero]; conv_lhs => rw [← h0]
    exact left 0
  have e := right _ (mem x hx)
  refine ⟨?_, ?_, ?_⟩
  · have := (gderiv _ (mem x hx)).comp x ((hasDerivAt_id x).const_mul r)
    simpa [mul_comm, Function.comp_def] using this
  · have : Θ M 0 ≤ Θ M (g (r*x)) := by rw [e, h0]; exact mul_nonneg hr.le hx.1
    exact hmono.le_iff_le.mp this
  · have : Θ M (g (r*x)) < Θ M J1 := by rw [e]; exact lt_of_le_of_lt (by nlinarith [hx.2]) h
    exact hmono.lt_iff_lt.mp this

/-- The device and the two kinds of motions used.
`motion`: global existence for the clamped backward problem (Peano for a bounded continuous field). -/
structure Device (M : Set ℝ) (R lam rho : ℝ) (h : ℝ → ℝ → ℝ) (Γ : ℝ → ℝ) : Prop where
  lam_pos : 0 < lam
  lam_R : lam * R ≤ 1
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

variable {lam rho : ℝ} {h : ℝ → ℝ → ℝ} {Γ : ℝ → ℝ}

lemma Γ_le_lam (hM : Masses M R) (D : Device M R lam rho h Γ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Γ x ≤ lam := by
  have hR : 0 < R := lt_of_lt_of_le one_pos (hM.one_le R hM.max_mem)
  have hc : ContinuousOn Γ (Icc 0 1) := fun y hy => (D.Γ_ode y hy).continuousWithinAt
  have : AntitoneOn Γ (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun y => -(h y (Γ y) * Γ y / R)) (fun y hy => ?_) (fun y hy => ?_)
    · exact (D.Γ_ode y (interior_subset hy)).mono interior_subset
    · have hy' := interior_subset hy
      have := D.nonneg y hy' _ (D.Γ_pos y hy')
      have := D.Γ_pos y hy'
      have : 0 ≤ h y (Γ y) * Γ y / R := by positivity
      linarith
  have := this (left_mem_Icc.mpr zero_le_one) hx hx.1
  rwa [D.Γ_zero] at this

/-- One back-path: strictly below the upper edge at `x0`, given the band inequality before `x0`. -/
lemma back (hM : Masses M R) (D : Device M R lam rho h Γ) {r x0 u : ℝ} {tau : ℝ → ℝ}
    (tau0 : tau 0 = 0)
    (htau : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x)
    (hx0 : x0 ∈ Icc (0:ℝ) 1)
    (hQ : ∀ s ∈ Icc (0:ℝ) 1, s < x0 → ∀ w ∈ Icc (Γ s) (G M (tau s))⁻¹, h s w < r * G M (tau s))
    (hlo : Γ x0 < u) (hhi : u < (G M (tau x0))⁻¹) :
    h x0 u ≤ rho * G M (tau x0) := by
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
    have := Γ_le_lam hM D hs
    have hR1 := hM.one_le R hM.max_mem
    nlinarith [D.lam_R, D.lam_pos]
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
      (fun s hs => (htau s (sub hs)).1.continuousAt.continuousWithinAt)).div_const _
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
    have v1 : v s ≤ 1 := vb.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau s (sub hs)).2))
    have e : min (max (v s) (Γ s)) 1 = v s := by
      rw [max_eq_left (above s hs), min_eq_left v1]
    have hh := hQ s (sub hs) hsx (v s) ⟨above s hs, vb⟩
    have d1 := (vode s hs).log (vpos s hs).ne'
    rw [e] at d1
    have d2 := (((htau s (sub hs)).1.hasDerivWithinAt (s := Icc 0 x0)).const_sub t).div_const mu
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
    exact this.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau 0 (sub i0)).2))
  have motion_true : ∀ s ∈ Icc 0 x0,
      HasDerivWithinAt v (-(h s (v s) * v s / mu)) (Icc 0 x0) s := by
    intro s hs
    have v1 : v s ≤ 1 :=
      (inband s hs (wneg s hs).le).trans (inv_le_one_of_one_le₀ (one_le_G hM (htau s (sub hs)).2))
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

/-- The band inequality, by first failure. -/
lemma band (hM : Masses M R) (D : Device M R lam rho h Γ) {r : ℝ} {tau : ℝ → ℝ} (hr : rho < r)
    (tau0 : tau 0 = 0)
    (htau : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (Γ x) (G M (tau x))⁻¹, h x u < r * G M (tau x) := by
  by_contra hc
  push Not at hc
  obtain ⟨x1, hx1, u1, hu1, hbad1⟩ := hc
  have Γc : ContinuousOn Γ (Icc 0 1) := fun y hy => (D.Γ_ode y hy).continuousWithinAt
  have tc : ContinuousOn tau (Icc 0 1) := fun y hy => (htau y hy).1.continuousAt.continuousWithinAt
  have Gc : ContinuousOn (fun x => G M (tau x)) (Icc 0 1) := (G_cont hM).comp_continuousOn tc
  have Γmin : ∃ c > 0, ∀ x ∈ Icc (0:ℝ) 1, c ≤ Γ x := by
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) Γc
    exact ⟨Γ y, D.Γ_pos y hy, fun x hx => hmin hx⟩
  obtain ⟨c, c0, hc⟩ := Γmin
  -- compact set of bad points
  let K : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc c 1
  let B := {p : ℝ × ℝ | p ∈ K ∧ Γ p.1 ≤ p.2 ∧ p.2 ≤ (G M (tau p.1))⁻¹ ∧
    r * G M (tau p.1) ≤ h p.1 p.2}
  have Kcpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have fstK : MapsTo Prod.fst K (Icc (0:ℝ) 1) := fun p hp => hp.1
  have Bcl : IsClosed B := by
    have s1 : IsClosed {p ∈ K | Γ p.1 ≤ p.2} :=
      Kcpt.isClosed.isClosed_le (Γc.comp continuousOn_fst fstK) continuousOn_snd
    have s2 : IsClosed {p ∈ K | p.2 ≤ (G M (tau p.1))⁻¹} :=
      Kcpt.isClosed.isClosed_le continuousOn_snd
        ((Gc.inv₀ (fun x _ => (G_pos hM _).ne')).comp continuousOn_fst fstK)
    have s3 : IsClosed {p ∈ K | r * G M (tau p.1) ≤ h p.1 p.2} := by
      refine Kcpt.isClosed.isClosed_le ((continuousOn_const.mul Gc).comp continuousOn_fst fstK) ?_
      exact D.cont.mono (fun p hp => ⟨hp.1, lt_of_lt_of_le c0 hp.2.1⟩)
    have : B = {p ∈ K | Γ p.1 ≤ p.2} ∩ {p ∈ K | p.2 ≤ (G M (tau p.1))⁻¹}
        ∩ {p ∈ K | r * G M (tau p.1) ≤ h p.1 p.2} := by
      ext p; simp only [B, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [this]; exact (s1.inter s2).inter s3
  have Bcpt : IsCompact B := Kcpt.of_isClosed_subset Bcl (fun p hp => hp.1)
  have inB : ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (Γ x) (G M (tau x))⁻¹, r * G M (tau x) ≤ h x u →
      (x, u) ∈ B := by
    intro x hx u hu hb
    have u1 : u ≤ 1 := hu.2.trans (inv_le_one_of_one_le₀ (one_le_G hM (htau x hx).2))
    exact ⟨⟨hx, (hc x hx).trans hu.1, u1⟩, hu.1, hu.2, hb⟩
  obtain ⟨p, pB, pmin⟩ := Bcpt.exists_isMinOn ⟨_, inB x1 hx1 u1 hu1 hbad1⟩ continuousOn_fst
  obtain ⟨⟨x0K, _⟩, plo, phi, pbad⟩ := pB
  set x0 := p.1 with hx0d
  set u := p.2 with hud
  have before : ∀ s ∈ Icc (0:ℝ) 1, s < x0 → ∀ w ∈ Icc (Γ s) (G M (tau s))⁻¹,
      h s w < r * G M (tau s) := by
    intro s hs hsx w hw
    by_contra hn
    push Not at hn
    exact absurd (pmin (inB s hs w hw hn)) (not_le.mpr hsx)
  have Gx := G_pos hM (tau x0)
  have le : h x0 u ≤ rho * G M (tau x0) := by
    rcases eq_or_lt_of_le plo with e | lt
    · -- on Γ itself: the heavy body is a motion
      have sub : Icc 0 x0 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right x0K.2
      have hR : 0 < R := lt_of_lt_of_le one_pos (hM.one_le R hM.max_mem)
      have lam1 : lam ≤ 1 := by
        have := hM.one_le R hM.max_mem
        nlinarith [D.lam_R, D.lam_pos]
      have lim := D.limit R hM.max_mem x0 x0K Γ (fun s hs => D.Γ_pos s (sub hs))
        (fun s hs => (D.Γ_ode s (sub hs)).mono sub) (by rw [D.Γ_zero]; exact ⟨le_rfl, lam1⟩)
      rw [D.Γ_zero, e] at lim
      have u0 : 0 < u := e ▸ D.Γ_pos x0 x0K
      have n := D.nonneg x0 x0K u u0
      -- rho R lam ≤ rho; combine with u ≤ 1/G and, if strict, continuity below
      rcases eq_or_lt_of_le phi with eq | lt
      · have h1 : h x0 u * u ≤ rho := by
          refine lim.trans ?_
          have := mul_le_mul_of_nonneg_left D.lam_R D.rho_pos.le
          nlinarith
        rw [eq, ← div_eq_mul_inv, div_le_iff₀ Gx] at h1
        rw [eq]; exact h1
      · have cl : ∀ w ∈ Ioo (Γ x0) (G M (tau x0))⁻¹, h x0 w ≤ rho * G M (tau x0) :=
          fun w hw => back hM D tau0 htau x0K before hw.1 hw.2
        rw [e] at cl
        have hcw : ContinuousOn (fun w => h x0 w) (Ioi 0) :=
          D.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨x0K, hw⟩)
        have ca : ContinuousAt (fun w => h x0 w) u := hcw.continuousAt (Ioi_mem_nhds u0)
        have : (𝓝[Ioo u (G M (tau x0))⁻¹] u).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsGT lt]; infer_instance
        exact le_of_tendsto (ca.continuousWithinAt (s := Ioo u (G M (tau x0))⁻¹))
          (eventually_nhdsWithin_of_forall cl)
    · have u0 : 0 < u := lt_trans (D.Γ_pos x0 x0K) lt
      have cl : ∀ w ∈ Ioo (Γ x0) u, h x0 w ≤ rho * G M (tau x0) :=
        fun w hw => back hM D tau0 htau x0K before hw.1 (lt_of_lt_of_le hw.2 phi)
      have hcw : ContinuousOn (fun w => h x0 w) (Ioi 0) :=
        D.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨x0K, hw⟩)
      have ca : ContinuousAt (fun w => h x0 w) u := hcw.continuousAt (Ioi_mem_nhds u0)
      have : (𝓝[Ioo (Γ x0) u] u).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT lt]; infer_instance
      exact le_of_tendsto (ca.continuousWithinAt (s := Ioo (Γ x0) u))
        (eventually_nhdsWithin_of_forall cl)
  have : rho * G M (tau x0) < r * G M (tau x0) := mul_lt_mul_of_pos_right hr Gx
  linarith

/-- `J 1 = R log (lam / Γ 1)` obeys `∫₀^{J 1} dT/G ≤ rho`. -/
theorem barrier_bound (hM : Masses M R) (D : Device M R lam rho h Γ) :
    Θ M (R * log (lam / Γ 1)) ≤ rho := by
  set J := fun x => R * log (lam / Γ x) with hJ
  have hR : 0 < R := lt_of_lt_of_le one_pos (hM.one_le R hM.max_mem)
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have J1nn : 0 ≤ J 1 := by
    refine mul_nonneg hR.le (log_nonneg ?_)
    rw [le_div_iff₀ (D.Γ_pos 1 i1), one_mul]; exact Γ_le_lam hM D i1
  show Θ M (J 1) ≤ rho
  by_contra hc
  push Not at hc
  obtain ⟨r, r1, r2⟩ := exists_between hc
  obtain ⟨tau, tau0, ht⟩ := exists_tau hM (D.rho_pos.trans r1) J1nn r2
  have htau : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt tau (r * G M (tau x)) x ∧ 0 ≤ tau x :=
    fun x hx => ⟨(ht x hx).1, (ht x hx).2.1⟩
  have Q := band hM D r1 tau0 htau
  have Jd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt J (h x (Γ x)) (Icc 0 1) x := by
    intro x hx
    have p := D.Γ_pos x hx
    have d := ((D.Γ_ode x hx).log p.ne').const_sub (log lam) |>.const_mul R
    have e : R * -(-(h x (Γ x) * Γ x / R) / Γ x) = h x (Γ x) := by
      field_simp
    rw [e] at d
    refine d.congr (fun y hy => ?_) ?_
    · simp only [hJ]; rw [log_div D.lam_pos.ne' (D.Γ_pos y hy).ne']
    · simp only [hJ]; rw [log_div D.lam_pos.ne' p.ne']
  have le : ∀ x ∈ Icc (0:ℝ) 1, J x ≤ tau x := by
    intro x hx
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := J) (f' := fun x => h x (Γ x))
      (a := 0) (b := 1) (fun y hy => (Jd y hy).continuousWithinAt) (fun y hy => ?_)
      (B := tau) (B' := fun y => r * G M (tau y)) ?_
      (fun y hy => (htau y hy).1.continuousAt.continuousWithinAt)
      (fun y hy => (htau y (Ico_subset_Icc_self hy)).1.hasDerivWithinAt) (fun y hy e => ?_) hx
    · exact (Jd y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    · simp [hJ, D.Γ_zero, D.lam_pos.ne', tau0]
    · have hy' := Ico_subset_Icc_self hy
      have p := D.Γ_pos y hy'
      have Gy := G_pos hM (tau y)
      have Γeq : Γ y = lam * exp (-(tau y) / R) := by
        have : log (lam / Γ y) = tau y / R := by
          rw [eq_div_iff hR.ne', mul_comm]; exact e
        have h2 := congrArg exp this
        rw [exp_log (div_pos D.lam_pos p)] at h2
        rw [neg_div, exp_neg, ← h2]
        have := D.lam_pos.ne'
        field_simp
      have inb : Γ y ≤ (G M (tau y))⁻¹ := by
        rw [Γeq, ← one_div, le_div_iff₀ Gy]
        have he : exp (-(tau y) / R) * exp (tau y / R) = 1 := by
          rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
        calc lam * exp (-(tau y) / R) * G M (tau y)
            ≤ lam * exp (-(tau y) / R) * (R * exp (tau y / R)) :=
              mul_le_mul_of_nonneg_left (G_le hM hM.max_mem _)
                (mul_nonneg D.lam_pos.le (exp_pos _).le)
          _ = lam * R := by linear_combination (lam * R) * he
          _ ≤ 1 := D.lam_R
      exact Q y hy' (Γ y) ⟨le_rfl, inb⟩
  have := le 1 i1
  have := (ht 1 i1).2.2
  linarith

/-- Stopping the heavy slow body to `eps` costs at least `∫₀^{R log(1/eps)} dT/G`. -/
theorem stopping_bound (hM : Masses M R) (D : Device M R lam rho h Γ) {eps : ℝ} (he : 0 < eps)
    (stop : Γ 1 ≤ eps * lam) : Θ M (R * log (1 / eps)) ≤ rho := by
  have hR : 0 < R := lt_of_lt_of_le one_pos (hM.one_le R hM.max_mem)
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have p := D.Γ_pos 1 i1
  have hmono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  refine le_trans (hmono.monotone ?_) (barrier_bound hM D)
  refine mul_le_mul_of_nonneg_left (log_le_log (one_div_pos.mpr he) ?_) hR.le
  rw [div_le_div_iff₀ he p]; linarith

/-- The `motion` hypothesis holds (Picard-Lindelöf) when `h` is Lipschitz in `u` away from `0`. -/
theorem motion_of_lipschitz {h : ℝ → ℝ → ℝ} {Γ : ℝ → ℝ} {c : ℝ} (c0 : 0 < c) {K : NNReal}
    (cont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 1 ×ˢ Ioi 0))
    (lip : ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith K (h x) (Icc c 1))
    (Γc : ContinuousOn Γ (Icc 0 1)) (Γb : ∀ x ∈ Icc (0:ℝ) 1, c ≤ Γ x ∧ Γ x ≤ 1)
    {mu : ℝ} (mu1 : 1 ≤ mu) {x1 : ℝ} (hx1 : x1 ∈ Icc (0:ℝ) 1) (u1 : ℝ) :
    ∃ v : ℝ → ℝ, v x1 = u1 ∧ ∀ s ∈ Icc 0 x1,
      HasDerivWithinAt v (-(h s (min (max (v s) (Γ s)) 1) * min (max (v s) (Γ s)) 1 / mu))
        (Icc 0 x1) s := by
  have mu0 : 0 < mu := by linarith
  have sub : Icc 0 x1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx1.2
  have c1 : c ≤ 1 := (Γb x1 hx1).1.trans (Γb x1 hx1).2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc c 1))
    |>.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => h p.1 p.2)
      (cont.mono (fun p hp => ⟨hp.1, lt_of_lt_of_le c0 hp.2.1⟩))
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 1)
    ⟨left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr c1⟩)
  set cl : ℝ → ℝ → ℝ := fun s v => min (max v (Γ s)) 1 with hcl
  have clm : ∀ s ∈ Icc (0:ℝ) 1, ∀ v, cl s v ∈ Icc c 1 := fun s hs v =>
    ⟨le_min ((Γb s hs).1.trans (le_max_right _ _)) c1, min_le_right _ _⟩
  have hb : ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc c 1, |h s u| ≤ B := fun s hs u hu => by
    simpa using hB (s, u) ⟨hs, hu⟩
  let f : ℝ → ℝ → ℝ := fun s v => -(h s (cl s v) * cl s v / mu)
  have hpl : IsPicardLindelof f (tmin := 0) (tmax := x1) ⟨x1, right_mem_Icc.mpr hx1.1⟩ u1
      B.toNNReal 0 B.toNNReal (B.toNNReal + K) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · refine (LipschitzOnWith.of_dist_le_mul (fun a _ b _ => ?_))
      have ha := clm t (sub ht) a
      have hb' := clm t (sub ht) b
      have d : |cl t a - cl t b| ≤ |a - b| := by
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
        exact abs_max_sub_max_le_abs _ _ _
      have l : |h t (cl t a) - h t (cl t b)| ≤ K * |cl t a - cl t b| := by
        have := (lip t (sub ht)).dist_le_mul _ ha _ hb'
        simpa [Real.dist_eq] using this
      have key : |h t (cl t a) * cl t a - h t (cl t b) * cl t b| ≤ (B + K) * |a - b| := by
        have e : h t (cl t a) * cl t a - h t (cl t b) * cl t b
            = h t (cl t a) * (cl t a - cl t b) + (h t (cl t a) - h t (cl t b)) * cl t b := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        have q : |cl t b| ≤ 1 := by
          rw [abs_of_nonneg (c0.le.trans hb'.1)]; exact hb'.2
        refine add_le_add (mul_le_mul (hb t (sub ht) _ ha) d (abs_nonneg _) B0) ?_
        calc |h t (cl t a) - h t (cl t b)| * |cl t b|
            ≤ (K * |cl t a - cl t b|) * 1 := mul_le_mul l q (abs_nonneg _) (by positivity)
          _ ≤ K * |a - b| := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left d K.coe_nonneg
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add, Real.coe_toNNReal B B0]
      have : f t a - f t b = -((h t (cl t a) * cl t a - h t (cl t b) * cl t b) / mu) := by
        simp only [f]; ring
      rw [this, abs_neg, abs_div, abs_of_pos mu0]
      exact (div_le_self (abs_nonneg _) mu1).trans key
    · have cc : ContinuousOn (fun s => cl s x) (Icc 0 x1) :=
        (continuous_min.comp_continuousOn
          ((continuous_max.comp_continuousOn
            (continuousOn_const.prodMk (Γc.mono sub))).prodMk continuousOn_const))
      have hc : ContinuousOn (fun s => h s (cl s x)) (Icc 0 x1) :=
        cont.comp (continuousOn_id.prodMk cc)
          (fun s hs => ⟨sub hs, lt_of_lt_of_le c0 (clm s (sub hs) x).1⟩)
      exact ((hc.mul cc).div_const mu).neg
    · have q := clm t (sub ht) x
      have q0 : 0 ≤ cl t x := c0.le.trans q.1
      simp only [f]
      rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos mu0, abs_mul, abs_of_nonneg q0,
        Real.coe_toNNReal B B0]
      refine (div_le_self (mul_nonneg (abs_nonneg _) q0) mu1).trans ?_
      calc |h t (cl t x)| * cl t x ≤ B * 1 := mul_le_mul (hb t (sub ht) _ q) q.2 q0 B0
        _ = B := mul_one B
    · simp only [sub_self, sub_zero, NNReal.coe_zero]
      rw [max_eq_right hx1.1]
      exact mul_le_of_le_one_right (NNReal.coe_nonneg _) hx1.2
  obtain ⟨v, v1, hv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨v, v1, hv⟩

/-- Non-vacuity check: the free (undamped) device satisfies all hypotheses. -/
example : Device {1} 1 1 1 (fun _ _ => 0) (fun _ => 1) := by
  refine ⟨one_pos, by norm_num, one_pos, continuousOn_const, by simp, rfl, by simp, ?_, ?_, ?_⟩
  · intro x _; simpa using hasDerivWithinAt_const x (Icc (0:ℝ) 1) (1:ℝ)
  · intro mu _ x1 _ u1
    exact ⟨fun _ => u1, rfl, fun s _ => by simpa using hasDerivWithinAt_const s (Icc 0 x1) u1⟩
  · intro m hm x1 hx1 v vp _ v0
    have : m = 1 := hm
    subst this
    have h0 := vp 0 (left_mem_Icc.mpr hx1.1)
    simp; linarith

end ImpactCore
