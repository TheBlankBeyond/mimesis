import Mathlib

/-!
# Optimal memoryless ratio for general arrival sets

Same definitions as `EnergyOverlap`, in the namespace `ImpactGeneral`, with the base arrival condition
`u0 ∈ [lam, 1/m]`; by scaling this gives the result for every arrival set containing `[a, R a / m]`.
-/

namespace ImpactGeneral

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
    v 0 ∈ Icc lam (1 / m) → h x1 (v x1) * v x1 ≤ rho * m * v 0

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
  have v0mu : v 0 ≤ 1 / mu := by
    have k1 : u * G M t ≤ 1 := by
      have G0 : 0 < G M t := G_pos hM t
      have hu : u ≤ (G M t)⁻¹ := by
        have := inband x0 (right_mem_Icc.mpr hx0.1) (wneg x0 (right_mem_Icc.mpr hx0.1)).le
        rw [vx0] at this; simpa [ht] using this
      calc u * G M t ≤ (G M t)⁻¹ * G M t := mul_le_mul_of_nonneg_right hu G0.le
        _ = 1 := inv_mul_cancel₀ G0.ne'
    have k2 : u * exp (t / mu) * mu ≤ 1 := by
      rw [emu] at k1
      calc u * exp (t / mu) * mu = u * (mu * exp (t / mu)) := by ring
        _ ≤ 1 := k1
    rw [le_div_iff₀ mu0]
    exact (mul_le_mul_of_nonneg_right v0le mu0.le).trans k2
  have motion_true : ∀ s ∈ Icc 0 x0,
      HasDerivWithinAt v (-(h s (v s) * v s / mu)) (Icc 0 x0) s := by
    intro s hs
    have v1 : v s ≤ 1 :=
      (inband s hs (wneg s hs).le).trans (inv_le_one_of_one_le₀ (one_le_G hM (htau s (sub hs)).2))
    have e : min (max (v s) (Γ s)) 1 = v s := by
      rw [max_eq_left (above s hs), min_eq_left v1]
    have := vode s hs
    rwa [e] at this
  have lim := D.limit mu hmu x0 hx0 v vpos motion_true ⟨v0ge, v0mu⟩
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
      have lam1 : lam ≤ 1 / R := by
        rw [le_div_iff₀ hR]; exact D.lam_R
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

open Real Set

variable {M : Set ℝ} {R lam eps rho : ℝ} {Phi : ℝ → ℝ → ℝ}

structure Admissible (Phi : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => Phi p.1 p.2) (Icc 0 1 ×ˢ Ioi 0)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, ∀ u > 0, 0 ≤ Phi x u
  lip : ∀ a b : ℝ, 0 < a → ∃ K : NNReal, ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith K (Phi x) (Icc a b)

structure Motion (Phi : ℝ → ℝ → ℝ) (m u0 X : ℝ) (v : ℝ → ℝ) : Prop where
  init : v 0 = u0
  pos : ∀ s ∈ Icc 0 X, 0 < v s
  ode : ∀ s ∈ Icc 0 X, HasDerivWithinAt v (-(Phi s (v s) / m)) (Icc 0 X) s

structure HasRatio (M : Set ℝ) (lam eps : ℝ) (Phi : ℝ → ℝ → ℝ) (rho : ℝ) : Prop where
  limit : ∀ m ∈ M, ∀ u0 ∈ Icc lam (1 / m), ∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v →
    Phi X (v X) ≤ rho * m * u0
  stop : ∀ m ∈ M, ∀ u0 ∈ Icc lam (1 / m), ∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0

noncomputable def I (M : Set ℝ) (R eps : ℝ) : ℝ := Θ M (R * log (1 / eps))

/-- Every admissible device has ratio at least `I`. -/
theorem lower_bound (hM : Masses M R) (lam0 : 0 < lam) (lamR : lam * R ≤ 1) (e0 : 0 < eps)
    (e1 : eps < 1) (hPhi : Admissible Phi) (hr : HasRatio M lam eps Phi rho) :
    I M R eps ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have lam1 : lam ≤ 1 := by nlinarith
  set h : ℝ → ℝ → ℝ := fun x u => Phi x u / u with hh
  set c := eps * lam / 2 with hc
  have c0 : 0 < c := by positivity
  have el : eps * lam < lam := mul_lt_of_lt_one_left lam0 e1
  have cl : c < lam := by
    have : 0 < eps * lam := by positivity
    rw [hc]; linarith
  have c1 : c ≤ 1 := by linarith
  have hcont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 1 ×ˢ Ioi 0) := by
    refine ContinuousOn.div hPhi.cont continuousOn_snd ?_
    rintro ⟨x, u⟩ ⟨_, hu⟩
    exact ne_of_gt hu
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, ∀ u > 0, 0 ≤ h x u := fun x hx u hu =>
    div_nonneg (hPhi.nonneg x hx u hu) hu.le
  have mulh : ∀ x u : ℝ, u ≠ 0 → h x u * u = Phi x u := fun x u hu => div_mul_cancel₀ _ hu
  -- h is Lipschitz on [c,1]
  have hlip : ∃ K : NNReal, ∀ x ∈ Icc (0:ℝ) 1, LipschitzOnWith K (h x) (Icc c 1) := by
    obtain ⟨K, hK⟩ := hPhi.lip c 1 c0
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc c 1))
      |>.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => Phi p.1 p.2)
        (hPhi.cont.mono (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc c 1) => ⟨hp.1, lt_of_lt_of_le c0 hp.2.1⟩))
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 1)
      ⟨left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr c1⟩)
    refine ⟨(K / c + B / c^2 : ℝ).toNNReal, fun x hx => LipschitzOnWith.of_dist_le_mul
      (fun a ha b hb => ?_)⟩
    have a0 : 0 < a := lt_of_lt_of_le c0 ha.1
    have b0 : 0 < b := lt_of_lt_of_le c0 hb.1
    have d1 : |Phi x a - Phi x b| ≤ K * |a - b| := by
      simpa [Real.dist_eq] using (hK x hx).dist_le_mul a ha b hb
    have d2 : |Phi x b| ≤ B := by simpa using hB (x, b) ⟨hx, hb⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have e : h x a - h x b = (Phi x a - Phi x b) / a + Phi x b * (b - a) / (a * b) := by
      simp only [hh]; field_simp; ring
    rw [e, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos a0, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) d1 c0 ha.1
    · rw [abs_div, abs_mul, abs_of_pos (mul_pos a0 b0), abs_sub_comm b a, div_mul_eq_mul_div]
      refine div_le_div₀ (by positivity) (mul_le_mul d2 le_rfl (abs_nonneg _) B0) (by positivity) ?_
      rw [sq]; exact mul_le_mul ha.1 hb.1 c0.le a0.le
  obtain ⟨K, hK⟩ := hlip
  clear_value h
  -- forward solution of the heavy slow body, clamped to [c,1] (solve backwards in y = 1 - x)
  have flip : MapsTo (fun y : ℝ => 1 - y) (Icc 0 1) (Icc 0 1) := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨v, v1, hv⟩ := motion_of_lipschitz (h := fun y u => -h (1 - y) u) (Γ := fun _ => c)
    (c := c) c0 (K := K)
    (by
      refine (hcont.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) ?_ (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => ⟨flip hp.1, hp.2⟩)).neg
      exact ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn)
    (fun x hx => LipschitzOnWith.of_dist_le_mul (fun a ha b hb => by
      rw [dist_neg_neg]; exact (hK _ (flip hx)).dist_le_mul a ha b hb))
    continuousOn_const (fun _ _ => ⟨le_rfl, c1⟩) R1 (right_mem_Icc.mpr zero_le_one) lam
  set z : ℝ → ℝ := fun x => v (1 - x) with hz
  set k : ℝ → ℝ := fun x => min (max (z x) c) 1 with hk
  have kpos : ∀ x, 0 < k x := fun x => lt_min (lt_of_lt_of_le c0 (le_max_right _ _)) one_pos
  have z0 : z 0 = lam := by simp [hz, v1]
  have zode : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt z (-(h x (k x) * k x / R)) (Icc 0 1) x := by
    intro x hx
    have d := (hv (1 - x) (flip hx)).comp x
      (((hasDerivAt_id x).const_sub 1).hasDerivWithinAt (s := Icc 0 1)) flip
    have e : 1 - (1 - x) = x := by ring
    simp only [Function.comp_def, id, e] at d
    exact d.congr_deriv (by simp only [hk, hz]; ring)
  have zc : ContinuousOn z (Icc 0 1) := fun x hx => (zode x hx).continuousWithinAt
  have zanti : AntitoneOn z (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) zc
      (f' := fun x => -(h x (k x) * k x / R))
      (fun x hx => (zode x (interior_subset hx)).mono interior_subset) (fun x hx => ?_)
    have := hnn x (interior_subset hx) _ (kpos x)
    have := kpos x
    have : 0 ≤ h x (k x) * k x / R := by positivity
    linarith
  -- as long as z ≥ eps*lam the clamp is inactive and z is a true motion
  have true_motion : ∀ X ∈ Icc (0:ℝ) 1, eps * lam ≤ z X → Motion Phi R lam X z := by
    intro X hX hzX
    have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hX.2
    have low : ∀ s ∈ Icc 0 X, eps * lam ≤ z s := fun s hs =>
      hzX.trans (zanti (sub hs) hX hs.2)
    have zpos : ∀ s ∈ Icc 0 X, 0 < z s := fun s hs => lt_of_lt_of_le (by positivity) (low s hs)
    refine ⟨z0, zpos, fun s hs => ?_⟩
    have e : k s = z s := by
      have h1 : z s ≤ 1 := by
        have := zanti (left_mem_Icc.mpr zero_le_one) (sub hs) hs.1
        rw [z0] at this; linarith
      have h2 : c ≤ z s := by
        have : 0 < eps * lam := by positivity
        have := low s hs
        rw [hc]; linarith
      simp only [hk]; rw [max_eq_left h2, min_eq_left h1]
    have d := (zode s (sub hs)).mono sub
    rwa [e, mulh _ _ (zpos s hs).ne'] at d
  have lamA : lam ∈ Icc lam (1 / R) := ⟨le_rfl, by rw [le_div_iff₀ R0]; exact lamR⟩
  have z1 : z 1 ≤ eps * lam := by
    by_contra hn
    push Not at hn
    have := hr.stop R hM.max_mem lam lamA z (true_motion 1 (right_mem_Icc.mpr zero_le_one) hn.le)
    linarith
  obtain ⟨X, hX, zX⟩ := intermediate_value_Icc' zero_le_one zc
    (show eps * lam ∈ Icc (z 1) (z 0) by rw [z0]; exact ⟨z1, el.le⟩)
  have X0 : 0 < X := lt_of_le_of_ne hX.1 (fun e => by rw [← e, z0] at zX; linarith)
  have mot := true_motion X hX zX.ge
  have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hX.2
  have rpos : 0 < rho := by
    by_contra hn
    push Not at hn
    have zero : ∀ s ∈ Icc 0 X, Phi s (z s) = 0 := by
      intro s hs
      have m' : Motion Phi R lam s z := by
        have s1 := sub hs
        exact true_motion s s1 (zX.symm.le.trans (zanti s1 hX hs.2))
      have a := hr.limit R hM.max_mem lam lamA s (sub hs) z m'
      have b := hPhi.nonneg s (sub hs) _ (mot.pos s hs)
      have : rho * R * lam ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn R0.le) lam0.le
      linarith
    have := constant_of_has_deriv_right_zero (f := z) (a := 0) (b := X)
      (zc.mono sub) (fun s hs => by
        have d := mot.ode s (Ico_subset_Icc_self hs)
        rw [zero s (Ico_subset_Icc_self hs), zero_div, neg_zero] at d
        exact d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) X (right_mem_Icc.mpr hX.1)
    rw [zX, z0] at this; linarith
  -- rescale [0,X] to [0,1]
  have scale : ∀ x ∈ Icc (0:ℝ) 1, X * x ∈ Icc (0:ℝ) 1 := fun x hx =>
    ⟨mul_nonneg X0.le hx.1, (mul_le_of_le_one_right X0.le hx.2).trans hX.2⟩
  have inX : ∀ x ∈ Icc (0:ℝ) 1, X * x ∈ Icc 0 X := fun x hx =>
    ⟨mul_nonneg X0.le hx.1, mul_le_of_le_one_right X0.le hx.2⟩
  have D : Device M R lam (X * rho) (fun x u => X * h (X * x) u) (fun x => z (X * x)) := by
    refine ⟨lam0, lamR, mul_pos X0 rpos, ?_, ?_, by simp [z0], fun x hx => mot.pos _ (inX x hx),
      ?_, ?_, ?_⟩
    · refine continuousOn_const.mul (hcont.comp (f := fun p : ℝ × ℝ => (X * p.1, p.2)) ?_
        (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => ⟨scale _ hp.1, hp.2⟩))
      exact ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
    · exact fun x hx u hu => mul_nonneg X0.le (hnn _ (scale x hx) u hu)
    · intro x hx
      have d := (mot.ode (X * x) (inX x hx)).comp x
        (((hasDerivAt_id x).const_mul X).hasDerivWithinAt (s := Icc 0 1)) (fun y hy => inX y hy)
      simp only [Function.comp_def, id] at d
      refine d.congr_deriv ?_
      rw [← mulh _ _ (mot.pos _ (inX x hx)).ne']; ring
    · intro mu hmu x1 hx1 u1
      refine motion_of_lipschitz (h := fun x u => X * h (X * x) u) (Γ := fun x => z (X * x))
        (c := eps * lam) (by positivity) (K := X.toNNReal * K) ?_ ?_ ?_ ?_ (hM.one_le mu hmu) hx1 u1
      · refine continuousOn_const.mul (hcont.comp (f := fun p : ℝ × ℝ => (X * p.1, p.2)) ?_
          (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => ⟨scale _ hp.1, hp.2⟩))
        exact ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      · intro x hx
        refine LipschitzOnWith.of_dist_le_mul (fun a ha b hb => ?_)
        have c2 : c ≤ eps * lam := by
          have : 0 < eps * lam := by positivity
          rw [hc]; linarith
        have := (hK _ (scale x hx)).dist_le_mul a ⟨c2.trans ha.1, ha.2⟩ b ⟨c2.trans hb.1, hb.2⟩
        rw [Real.dist_eq, Real.dist_eq] at this ⊢
        rw [NNReal.coe_mul, Real.coe_toNNReal X X0.le, ← mul_sub, abs_mul, abs_of_pos X0, mul_assoc]
        exact mul_le_mul_of_nonneg_left this X0.le
      · exact zc.comp (continuous_const.mul continuous_id).continuousOn (fun x hx => scale x hx)
      · intro x hx
        refine ⟨zX.symm.le.trans (zanti (scale x hx) hX (inX x hx).2), ?_⟩
        have := zanti (left_mem_Icc.mpr zero_le_one) (scale x hx) (scale x hx).1
        rw [z0] at this; exact this.trans lam1
    · intro m hm x1 hx1 w wpos wode w0
      have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
      have Xx := scale x1 hx1
      have back : MapsTo (fun s => s / X) (Icc 0 (X * x1)) (Icc 0 x1) := fun s hs =>
        ⟨div_nonneg hs.1 X0.le, (div_le_iff₀ X0).mpr (by rw [mul_comm]; exact hs.2)⟩
      have mw : Motion Phi m (w 0) (X * x1) (fun s => w (s / X)) := by
        refine ⟨by simp, fun s hs => wpos _ (back hs), fun s hs => ?_⟩
        have d1 : HasDerivWithinAt (fun y : ℝ => y / X) (1 / X) (Icc 0 (X * x1)) s :=
          ((hasDerivAt_id s).div_const X).hasDerivWithinAt
        have d := HasDerivWithinAt.comp (h₂ := w) (h := fun y : ℝ => y / X) s
          (wode (s / X) (back hs)) d1 back
        refine d.congr_deriv ?_
        have e : X * (s / X) = s := by field_simp
        rw [e, ← mulh s _ (wpos _ (back hs)).ne']
        field_simp
      have lim := hr.limit m hm (w 0) w0 (X * x1) Xx _ mw
      have e : X * x1 / X = x1 := by field_simp
      simp only [e] at lim
      have p := wpos x1 (right_mem_Icc.mpr hx1.1)
      rw [← mulh _ _ p.ne'] at lim
      calc X * h (X * x1) (w x1) * w x1 = X * (h (X * x1) (w x1) * w x1) := by ring
        _ ≤ X * (rho * m * w 0) := mul_le_mul_of_nonneg_left lim X0.le
        _ = X * rho * m * w 0 := by ring
  have main := barrier_bound hM D
  have e : lam / z (X * 1) = 1 / eps := by
    rw [mul_one, zX]; field_simp
  rw [e] at main
  exact main.trans (mul_le_of_le_one_left rpos.le hX.2)

/-- The metered orifice attains `I` for every mass and every `u0 > 0`, with motions existing over the whole
stroke. -/
theorem attained (hM : Masses M R) (e0 : 0 < eps) (e1 : eps < 1) :
    ∃ Phi, Admissible Phi ∧ ∀ m ∈ M, ∀ u0 > (0:ℝ),
      (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v → Phi X (v X) ≤ I M R eps * m * u0) ∧
      (∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0) ∧
      ∃ v, Motion Phi m u0 1 v := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  set N := R * log (1 / eps) with hN
  have N0 : 0 < N := mul_pos R0 (log_pos (by rw [lt_div_iff₀ e0]; linarith))
  have mono : StrictMono (Θ M) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ M 0 = 0 := by simp [Θ]
  have I0 : 0 < Θ M N := h0 ▸ mono N0
  obtain ⟨tau, tau0, ht⟩ := exists_tau hM I0 (by linarith : (0:ℝ) ≤ N + 1) (mono (by linarith))
  have tc : ContinuousOn tau (Icc 0 1) := fun x hx => (ht x hx).1.continuousAt.continuousWithinAt
  have Gc : ContinuousOn (fun x => G M (tau x)) (Icc 0 1) := (G_cont hM).comp_continuousOn tc
  have tau1 : tau 1 = N := by
    have d : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => Θ M (tau x) - Θ M N * x) 0 x := by
      intro x hx
      have := ((Θ_deriv hM (tau x)).comp x (ht x hx).1).sub ((hasDerivAt_id x).const_mul (Θ M N))
      refine this.congr_deriv ?_
      have := (G_pos hM (tau x)).ne'
      field_simp
      ring
    have := constant_of_has_deriv_right_zero (f := fun x => Θ M (tau x) - Θ M N * x) (a := 0) (b := 1)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
    simp only [tau0, h0, mul_one, mul_zero, sub_zero] at this
    exact mono.injective (by linarith)
  set Phi : ℝ → ℝ → ℝ := fun x u => Θ M N * G M (tau x) * u with hP
  have adm : Admissible Phi := by
    refine ⟨?_, fun x hx u hu => ?_, fun a b _ => ?_⟩
    · exact (continuousOn_const.mul (Gc.comp continuousOn_fst (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => hp.1))).mul continuousOn_snd
    · exact mul_nonneg (mul_nonneg I0.le (G_pos hM _).le) hu.le
    · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn Gc
      refine ⟨(Θ M N * B).toNNReal, fun x hx => LipschitzOnWith.of_dist_le_mul (fun p _ q _ => ?_)⟩
      have g := G_pos hM (tau x)
      have gB : G M (tau x) ≤ B := (le_abs_self _).trans (by simpa using hB x hx)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg I0.le (g.le.trans gB))]
      simp only [hP]
      rw [← mul_sub, abs_mul, abs_of_pos (mul_pos I0 g)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gB I0.le) (abs_nonneg _)
  -- closed form of every motion
  have sol : ∀ m ∈ M, ∀ u0 X : ℝ, X ∈ Icc (0:ℝ) 1 → ∀ v, Motion Phi m u0 X v →
      v X = u0 * exp (-(tau X) / m) := by
    intro m hm u0 X hX v mv
    have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hX.2
    have d : ∀ s ∈ Icc 0 X, HasDerivWithinAt (fun s => log (v s) + tau s / m) 0 (Icc 0 X) s := by
      intro s hs
      have d1 := (mv.ode s hs).log (mv.pos s hs).ne'
      have d2 := ((ht s (sub hs)).1.hasDerivWithinAt (s := Icc 0 X)).div_const m
      refine (d1.add d2).congr_deriv ?_
      have := (mv.pos s hs).ne'
      simp only [hP]; field_simp; ring
    have := constant_of_has_deriv_right_zero (f := fun s => log (v s) + tau s / m) (a := 0) (b := X)
      (fun s hs => (d s hs).continuousWithinAt)
      (fun s hs => (d s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      X (right_mem_Icc.mpr hX.1)
    have p0 := mv.pos 0 (left_mem_Icc.mpr hX.1)
    have pX := mv.pos X (right_mem_Icc.mpr hX.1)
    rw [mv.init] at p0
    rw [mv.init, tau0, zero_div, add_zero] at this
    have e : log (v X) = log (u0 * exp (-(tau X) / m)) := by
      rw [log_mul p0.ne' (exp_pos _).ne', log_exp, neg_div]; linarith
    exact log_injOn_pos pX (mul_pos p0 (exp_pos _)) e
  refine ⟨Phi, adm, fun m hm u0 u00 => ⟨fun X hX v mv => ?_, fun v mv => ?_, ?_⟩⟩
  · have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    rw [sol m hm u0 X hX v mv]
    show Θ M N * G M (tau X) * (u0 * exp (-(tau X) / m)) ≤ Θ M N * m * u0
    have key : G M (tau X) * exp (-(tau X) / m) ≤ m := by
      refine (mul_le_mul_of_nonneg_right (G_le hM hm _) (exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← exp_add, neg_div, add_neg_cancel, exp_zero, mul_one]
    have := mul_le_mul_of_nonneg_left key (mul_nonneg I0.le u00.le)
    nlinarith
  · have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    rw [sol m hm u0 1 (right_mem_Icc.mpr zero_le_one) v mv, tau1, mul_comm eps]
    refine mul_le_mul_of_nonneg_left ?_ u00.le
    have : exp (log eps) = eps := exp_log e0
    conv_rhs => rw [← this]
    refine exp_le_exp.mpr ?_
    rw [div_le_iff₀ m0, hN, one_div, log_inv]
    have : log eps ≤ 0 := (log_neg e0 e1).le
    nlinarith [hM.le_max m hm]
  · have m0 : 0 < m := lt_of_lt_of_le one_pos (hM.one_le m hm)
    refine ⟨fun s => u0 * exp (-(tau s) / m), by simp [tau0], fun s _ => mul_pos u00 (exp_pos _),
      fun s hs => ?_⟩
    have d := ((((ht s hs).1.neg).div_const m).exp.const_mul u0).hasDerivWithinAt (s := Icc 0 1)
    refine d.congr_deriv ?_
    simp only [hP, Pi.neg_apply]; ring

/-- `I` is the least ratio achievable by an admissible memoryless law. -/
theorem least_ratio (hM : Masses M R) (lam0 : 0 < lam) (lamR : lam * R ≤ 1) (e0 : 0 < eps)
    (e1 : eps < 1) :
    IsLeast {rho | ∃ Phi, Admissible Phi ∧ HasRatio M lam eps Phi rho} (I M R eps) := by
  refine ⟨?_, fun rho ⟨Phi, a, r⟩ => lower_bound hM lam0 lamR e0 e1 a r⟩
  obtain ⟨Phi, a, r⟩ := attained hM e0 e1
  exact ⟨Phi, a, fun m hm u0 hu => (r m hm u0 (lt_of_lt_of_le lam0 hu.1)).1,
    fun m hm u0 hu => (r m hm u0 (lt_of_lt_of_le lam0 hu.1)).2.1⟩

/-! ## Closed form for `M = [1, R]` -/

lemma masses_Icc {R : ℝ} (hR : 1 ≤ R) : Masses (Icc 1 R) R :=
  ⟨isCompact_Icc, fun _ h => h.1, fun _ h => h.2, ⟨hR, le_rfl⟩⟩

theorem I_Icc {R eps : ℝ} (hR : 1 ≤ R) (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) :
    I (Icc 1 R) R eps = 1 + log R / exp 1 - eps := by
  have hM := masses_Icc hR
  have R0 : 0 < R := by linarith
  set N := R * log (1 / eps) with hN
  have L1 : 1 ≤ log (1 / eps) := by
    have := log_le_log e0 e1
    rw [log_exp] at this
    rw [one_div, log_inv]; linarith
  have RN : R ≤ N := le_mul_of_one_le_right R0.le L1
  have val : ∀ T m : ℝ, m ∈ Icc 1 R → (∀ n ∈ Icc 1 R, m * exp (T / m) ≤ n * exp (T / n)) →
      G (Icc 1 R) T = m * exp (T / m) := by
    intro T m hm hmin
    refine le_antisymm (G_le hM hm T) ?_
    obtain ⟨mu, hmu, e⟩ := exists_min hM T
    rw [e]; exact hmin mu hmu
  have viaLog : ∀ T m n : ℝ, 0 < m → 0 < n → log m + T / m ≤ log n + T / n →
      m * exp (T / m) ≤ n * exp (T / n) := by
    intro T m n m0 n0 h
    have := exp_le_exp.mpr h
    rwa [exp_add, exp_add, exp_log m0, exp_log n0] at this
  have G1 : ∀ T ∈ Icc (0:ℝ) 1, G (Icc 1 R) T = exp T := by
    intro T hT
    have := val T 1 ⟨le_rfl, hR⟩ (fun n hn => by
      have n0 : 0 < n := by linarith [hn.1]
      refine viaLog T 1 n one_pos n0 ?_
      have a := one_sub_inv_le_log_of_pos n0
      have b : T * (1 - n⁻¹) ≤ 1 * (1 - n⁻¹) :=
        mul_le_mul_of_nonneg_right hT.2 (sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.1))
      rw [log_one, div_one, zero_add, div_eq_mul_inv]
      nlinarith)
    simpa using this
  have G2 : ∀ T ∈ Icc (1:ℝ) R, G (Icc 1 R) T = T * exp 1 := by
    intro T hT
    have T0 : 0 < T := by linarith [hT.1]
    have := val T T hT (fun n hn => by
      have n0 : 0 < n := by linarith [hn.1]
      refine viaLog T T n T0 n0 ?_
      have a := log_le_sub_one_of_pos (div_pos T0 n0)
      rw [log_div T0.ne' n0.ne'] at a
      rw [div_self T0.ne']; linarith)
    rwa [div_self T0.ne'] at this
  have G3 : ∀ T ∈ Icc R N, G (Icc 1 R) T = R * exp (T / R) := by
    intro T hT
    exact val T R ⟨hR, le_rfl⟩ (fun n hn => by
      have n0 : 0 < n := by linarith [hn.1]
      refine viaLog T R n R0 n0 ?_
      have a := log_le_sub_one_of_pos (div_pos R0 n0)
      rw [log_div R0.ne' n0.ne'] at a
      have b : R * (1 / n - 1 / R) ≤ T * (1 / n - 1 / R) :=
        mul_le_mul_of_nonneg_right hT.1
          (sub_nonneg.mpr (one_div_le_one_div_of_le n0 hn.2))
      have c : R * (1 / n - 1 / R) = R / n - 1 := by field_simp
      have d : T * (1 / n - 1 / R) = T / n - T / R := by ring
      linarith)
  have ic : ∀ a b : ℝ, IntervalIntegrable (fun s => (G (Icc 1 R) s)⁻¹) MeasureTheory.volume a b :=
    fun a b => ((G_cont hM).inv₀ (fun s => (G_pos hM s).ne')).intervalIntegrable a b
  have p1 : ∫ s in (0:ℝ)..1, (G (Icc 1 R) s)⁻¹ = 1 - exp (-1) := by
    rw [intervalIntegral.integral_congr (g := fun s => exp (-s))
      (fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        simp only [G1 s hs, exp_neg])]
    rw [intervalIntegral.integral_comp_neg (f := exp), integral_exp, neg_zero, exp_zero]
  have p2 : ∫ s in (1:ℝ)..R, (G (Icc 1 R) s)⁻¹ = log R / exp 1 := by
    rw [intervalIntegral.integral_congr (g := fun s => s⁻¹ * (exp 1)⁻¹)
      (fun s hs => by
        rw [uIcc_of_le hR] at hs
        simp only [G2 s hs, mul_inv])]
    rw [intervalIntegral.integral_mul_const, integral_inv_of_pos one_pos R0, div_one, div_eq_mul_inv]
  have p3 : ∫ s in R..N, (G (Icc 1 R) s)⁻¹ = exp (-1) - eps := by
    have d : ∀ s ∈ uIcc R N, HasDerivAt (fun s => -exp (-(s / R))) (R * exp (s / R))⁻¹ s := by
      intro s _
      have := (((hasDerivAt_id s).div_const R).neg.exp).neg
      refine this.congr_deriv ?_
      simp only [id, Pi.neg_apply, exp_neg, mul_inv]; ring
    have ce : Continuous (fun s => (R * exp (s / R))⁻¹) :=
      (continuous_const.mul (continuous_exp.comp (continuous_id.div_const R))).inv₀
        (fun s => (mul_pos R0 (exp_pos _)).ne')
    rw [intervalIntegral.integral_congr (g := fun s => (R * exp (s / R))⁻¹)
      (fun s hs => by
        rw [uIcc_of_le RN] at hs
        simp only [G3 s hs]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt d (ce.intervalIntegrable _ _)]
    have e : N / R = log (1 / eps) := by rw [hN]; field_simp
    rw [e, div_self R0.ne', one_div, log_inv, neg_neg, exp_log e0]; ring
  show ∫ s in (0:ℝ)..N, (G (Icc 1 R) s)⁻¹ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (ic 0 R) (ic R N),
    ← intervalIntegral.integral_add_adjacent_intervals (ic 0 1) (ic 1 R), p1, p2, p3]
  ring

/-! ## General arrival sets -/

structure HasRatioA (M : Set ℝ) (A : ℝ → Set ℝ) (eps : ℝ) (Phi : ℝ → ℝ → ℝ) (rho : ℝ) : Prop where
  limit : ∀ m ∈ M, ∀ u0 ∈ A m, ∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v →
    Phi X (v X) ≤ rho * m * u0
  stop : ∀ m ∈ M, ∀ u0 ∈ A m, ∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0

/-- If every mass `m` can arrive at every squared speed in `[a, R a / m]`, no admissible device beats `I`. -/
theorem lower_bound_general {A : ℝ → Set ℝ} {a : ℝ} (hM : Masses M R) (a0 : 0 < a)
    (hA : ∀ m ∈ M, Icc a (R * a / m) ⊆ A m) (e0 : 0 < eps) (e1 : eps < 1)
    (hPhi : Admissible Phi) (hr : HasRatioA M A eps Phi rho) : I M R eps ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  set c := R * a with hc
  have c0 : 0 < c := mul_pos R0 a0
  set Psi : ℝ → ℝ → ℝ := fun x u => Phi x (c * u) / c with hPsi
  have adm : Admissible Psi := by
    refine ⟨?_, fun x hx u hu => div_nonneg (hPhi.nonneg x hx _ (mul_pos c0 hu)) c0.le, ?_⟩
    · refine (hPhi.cont.comp (f := fun p : ℝ × ℝ => (p.1, c * p.2)) ?_
        (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => ⟨hp.1, mul_pos c0 hp.2⟩)).div_const c
      exact (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
    · intro p q p0
      obtain ⟨K, hK⟩ := hPhi.lip (c * p) (c * q) (mul_pos c0 p0)
      refine ⟨K, fun x hx => LipschitzOnWith.of_dist_le_mul (fun y hy z hz => ?_)⟩
      have h1 := (hK x hx).dist_le_mul (c * y)
        ⟨mul_le_mul_of_nonneg_left hy.1 c0.le, mul_le_mul_of_nonneg_left hy.2 c0.le⟩ (c * z)
        ⟨mul_le_mul_of_nonneg_left hz.1 c0.le, mul_le_mul_of_nonneg_left hz.2 c0.le⟩
      rw [Real.dist_eq, Real.dist_eq] at h1 ⊢
      rw [← mul_sub, abs_mul, abs_of_pos c0] at h1
      simp only [hPsi]
      rw [← sub_div, abs_div, abs_of_pos c0, div_le_iff₀ c0]
      calc |Phi x (c * y) - Phi x (c * z)| ≤ K * (c * |y - z|) := h1
        _ = K * |y - z| * c := by ring
  have mot : ∀ m u0 X v, Motion Psi m u0 X v → Motion Phi m (c * u0) X (fun s => c * v s) := by
    intro m u0 X v mv
    refine ⟨by simp [mv.init], fun s hs => mul_pos c0 (mv.pos s hs), fun s hs => ?_⟩
    refine ((mv.ode s hs).const_mul c).congr_deriv ?_
    simp only [hPsi]; field_simp
  have arr : ∀ m ∈ M, ∀ u0 ∈ Icc (1 / R) (1 / m), c * u0 ∈ A m := by
    intro m hm u0 hu
    refine hA m hm ⟨?_, ?_⟩
    · calc a = c * (1 / R) := by rw [hc]; field_simp
        _ ≤ c * u0 := mul_le_mul_of_nonneg_left hu.1 c0.le
    · calc c * u0 ≤ c * (1 / m) := mul_le_mul_of_nonneg_left hu.2 c0.le
        _ = c / m := by ring
  have hr' : HasRatio M (1 / R) eps Psi rho := by
    refine ⟨fun m hm u0 hu X hX v mv => ?_, fun m hm u0 hu v mv => ?_⟩
    · have := hr.limit m hm _ (arr m hm u0 hu) X hX _ (mot _ _ _ _ mv)
      show Phi X (c * v X) / c ≤ _
      rw [div_le_iff₀ c0]
      calc Phi X (c * v X) ≤ rho * m * (c * u0) := this
        _ = rho * m * u0 * c := by ring
    · have := hr.stop m hm _ (arr m hm u0 hu) _ (mot _ _ _ _ mv)
      refine le_of_mul_le_mul_left ?_ c0
      calc c * v 1 ≤ eps * (c * u0) := this
        _ = c * (eps * u0) := by ring
  exact lower_bound hM (by positivity) (le_of_eq (by field_simp)) e0 e1 adm hr'

/-- Least ratio for general arrival sets with overlapping energies. -/
theorem least_ratio_general {A : ℝ → Set ℝ} {a : ℝ} (hM : Masses M R) (a0 : 0 < a)
    (hA : ∀ m ∈ M, Icc a (R * a / m) ⊆ A m) (Apos : ∀ m ∈ M, A m ⊆ Ioi 0)
    (e0 : 0 < eps) (e1 : eps < 1) :
    IsLeast {rho | ∃ Phi, Admissible Phi ∧ HasRatioA M A eps Phi rho} (I M R eps) := by
  refine ⟨?_, fun rho ⟨Phi, ad, r⟩ => lower_bound_general hM a0 hA e0 e1 ad r⟩
  obtain ⟨Phi, ad, r⟩ := attained hM e0 e1
  exact ⟨Phi, ad, fun m hm u0 hu => (r m hm u0 (Apos m hm hu)).1,
    fun m hm u0 hu => (r m hm u0 (Apos m hm hu)).2.1⟩

end ImpactGeneral
