import PriceOfLearning.DriftInequality

/-!
# White noise with drift: the integrated verification inequality

The pointwise inequality is integrated along absolutely continuous trajectories of the reduced two-variable system.
`t` is log-dose, `y ≥ 0` the pace, `ρ` the filter ratio. The reduction from the noisy sensor to this system is not
formalised.
-/

open MeasureTheory Set intervalIntegral
open scoped NNReal

namespace DriftIntegrated

/-- The continuous branch of `q`. -/
noncomputable def qt (lam κ r : ℝ) : ℝ :=
  1 - 2 * (1 / (1 + 2 * (1 / (1 + lam * κ)))) * (lam * r * κ / (1 - r)) ^ 3
    - 1 / (1 + 2 * (1 / (1 + lam * κ))) * (r / (1 / (1 + lam * κ))) ^ 2

/-- `g` as a function: constant (zero) for `ρ ≤ p`, derivative `q/(λρ)` above `p`. -/
noncomputable def g (lam κ ρ : ℝ) : ℝ :=
  ∫ r in (1 / (1 + lam * κ))..(max (1 / (1 + lam * κ)) ρ), qt lam κ r / (lam * r)

variable {lam κ : ℝ}

lemma p_pos (hl : 0 < lam) (hκ : 0 < κ) : 0 < 1 / (1 + lam * κ) := by
  have := mul_pos hl hκ; positivity

lemma p_lt_one (hl : 0 < lam) (hκ : 0 < κ) : 1 / (1 + lam * κ) < 1 := by
  have := mul_pos hl hκ
  rw [div_lt_one (by linarith)]; linarith

lemma contOn (hl : 0 < lam) (hκ : 0 < κ) {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun r => qt lam κ r / (lam * r)) (Icc (1 / (1 + lam * κ)) b) := by
  have hp := p_pos hl hκ
  have h1 : ∀ r ∈ Icc (1 / (1 + lam * κ)) b, (1 - r) ≠ 0 := fun r hr => by
    have := hr.2; exact ne_of_gt (by linarith)
  have h2 : ∀ r ∈ Icc (1 / (1 + lam * κ)) b, lam * r ≠ 0 := fun r hr =>
    ne_of_gt (mul_pos hl (lt_of_lt_of_le hp hr.1))
  have hc : ContinuousOn (fun r => lam * r * κ / (1 - r)) (Icc (1 / (1 + lam * κ)) b) :=
    ContinuousOn.div ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
      (continuousOn_const.sub continuousOn_id) h1
  have hq : ContinuousOn (fun r => qt lam κ r) (Icc (1 / (1 + lam * κ)) b) :=
    (continuousOn_const.sub (continuousOn_const.mul (hc.pow 3))).sub
      (continuousOn_const.mul ((continuousOn_id.div_const (1 / (1 + lam * κ))).pow 2))
  exact hq.div (continuousOn_const.mul continuousOn_id) h2

/-- `q ≤ 0` above `p`. -/
lemma qt_nonpos (hl : 0 < lam) (hκ : 0 < κ) {r : ℝ} (hr : 1 / (1 + lam * κ) ≤ r) (hr1 : r < 1) :
    qt lam κ r ≤ 0 := by
  have h1l : 0 < 1 + lam * κ := by have := mul_pos hl hκ; positivity
  set p := 1 / (1 + lam * κ) with hp
  have hp0 : 0 < p := p_pos hl hκ
  have hp1 : p < 1 := p_lt_one hl hκ
  set μ := 1 / (1 + 2 * p) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ3 : 1 < 3 * μ := by
    have h2p : 0 < 1 + 2 * p := by linarith
    have : 3 * μ = 3 / (1 + 2 * p) := by rw [hμ]; ring
    rw [this, one_lt_div h2p]; linarith
  have hx : 1 ≤ r / p := by rw [le_div_iff₀ hp0]; linarith
  have hs : 1 ≤ lam * r * κ / (1 - r) := by
    rw [le_div_iff₀ (by linarith)]
    have : 1 ≤ r * (1 + lam * κ) := by
      rw [hp, div_le_iff₀ h1l] at hr; exact hr
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hs) hμ0.le
  have h4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hx) hμ0.le
  show 1 - 2 * μ * (lam * r * κ / (1 - r)) ^ 3 - μ * (r / p) ^ 2 ≤ 0
  linarith

lemma integrable_g (hl : 0 < lam) (hκ : 0 < κ) {a b : ℝ} (ha : 1 / (1 + lam * κ) ≤ a)
    (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun r => qt lam κ r / (lam * r)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (contOn hl hκ hb).mono (Icc_subset_Icc ha le_rfl)

/-- `g ≤ 0`. -/
lemma g_nonpos (hl : 0 < lam) (hκ : 0 < κ) {ρ : ℝ} (hρ : ρ < 1) : g lam κ ρ ≤ 0 := by
  have hp1 := p_lt_one hl hκ
  have hp := p_pos hl hκ
  have hm : max (1 / (1 + lam * κ)) ρ < 1 := max_lt hp1 hρ
  have hle := le_max_left (1 / (1 + lam * κ)) ρ
  have h : 0 ≤ ∫ r in (1 / (1 + lam * κ))..(max (1 / (1 + lam * κ)) ρ),
      -(qt lam κ r / (lam * r)) := by
    refine integral_nonneg hle (fun r hr => ?_)
    have h1 := qt_nonpos hl hκ hr.1 (lt_of_le_of_lt hr.2 hm)
    have h2 : 0 < lam * r := mul_pos hl (lt_of_lt_of_le hp hr.1)
    have := div_nonpos_of_nonpos_of_nonneg h1 h2.le
    linarith
  rw [intervalIntegral.integral_neg] at h
  unfold g; linarith

/-- `g` is antitone below `1`. -/
lemma g_anti (hl : 0 < lam) (hκ : 0 < κ) {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    g lam κ b ≤ g lam κ a := by
  have hp1 := p_lt_one hl hκ
  have hp := p_pos hl hκ
  set p := 1 / (1 + lam * κ) with hpd
  have hmb : max p b < 1 := max_lt hp1 hb
  have hmab : max p a ≤ max p b := max_le_max le_rfl hab
  have hpa : p ≤ max p a := le_max_left _ _
  have h1 := integrable_g hl hκ (le_refl p) hpa (lt_of_le_of_lt hmab hmb)
  have h2 := integrable_g hl hκ hpa hmab hmb
  have h3 := integral_add_adjacent_intervals h1 h2
  have h4 : 0 ≤ ∫ r in (max p a)..(max p b), -(qt lam κ r / (lam * r)) := by
    refine integral_nonneg hmab (fun r hr => ?_)
    have hr1 : p ≤ r := hpa.trans hr.1
    have h1 := qt_nonpos hl hκ hr1 (lt_of_le_of_lt hr.2 hmb)
    have h2 : 0 < lam * r := mul_pos hl (lt_of_lt_of_le hp hr1)
    have := div_nonpos_of_nonpos_of_nonneg h1 h2.le
    linarith
  rw [intervalIntegral.integral_neg] at h4
  unfold g; rw [← hpd]; linarith

/-- Lipschitz below any `b < 1`. -/
lemma g_lipschitz (hl : 0 < lam) (hκ : 0 < κ) {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ≥0, LipschitzOnWith C (g lam κ) (Iic b) := by
  have hp1 := p_lt_one hl hκ
  set p := 1 / (1 + lam * κ) with hpd
  set b' := max p b with hb'
  have hb'1 : b' < 1 := max_lt hp1 hb
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (contOn hl hκ hb'1)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM p ⟨le_of_eq hpd.symm, le_max_left _ _⟩)
  refine ⟨⟨M, hM0⟩, LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)⟩
  have hxb : max p x ≤ b' := max_le_max le_rfl hx
  have hyb : max p y ≤ b' := max_le_max le_rfl hy
  have hpx : p ≤ max p x := le_max_left _ _
  have hpy : p ≤ max p y := le_max_left _ _
  have h1 := integrable_g hl hκ (le_refl p) hpx (lt_of_le_of_lt hxb hb'1)
  have h2 := integrable_g hl hκ (le_refl p) hpy (lt_of_le_of_lt hyb hb'1)
  have h3 : g lam κ x - g lam κ y
      = ∫ r in (max p y)..(max p x), qt lam κ r / (lam * r) := by
    unfold g; rw [← hpd]; exact integral_interval_sub_left h1 h2
  rw [Real.dist_eq, h3, ← Real.norm_eq_abs]
  have h4 : ‖∫ r in (max p y)..(max p x), qt lam κ r / (lam * r)‖
      ≤ M * |max p x - max p y| := by
    refine norm_integral_le_of_norm_le_const (fun r hr => hM r ?_)
    have hr' := uIoc_subset_uIcc hr
    have h5 : uIcc (max p y) (max p x) ⊆ Icc p b' :=
      uIcc_subset_Icc ⟨hpy, hyb⟩ ⟨hpx, hxb⟩
    exact hpd ▸ h5 hr'
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Real.dist_eq]
  have := abs_max_sub_max_le_abs x y p
  rwa [max_comm x, max_comm y] at this

/-- Derivative of `g` away from the joint `p`. -/
lemma g_hasDerivAt (hl : 0 < lam) (hκ : 0 < κ) {x : ℝ} (hx : x < 1)
    (hne : x ≠ 1 / (1 + lam * κ)) :
    HasDerivAt (g lam κ)
      (if x ≤ 1 / (1 + lam * κ) then 0 else qt lam κ x / (lam * x)) x := by
  have hp1 := p_lt_one hl hκ
  have hp := p_pos hl hκ
  set p := 1 / (1 + lam * κ) with hpd
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h.le]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    show g lam κ z = 0
    unfold g; rw [← hpd, max_eq_left (le_of_lt hz), integral_same]
  · rw [if_neg (not_le.2 h)]
    have hcont : ContinuousOn (fun r => qt lam κ r / (lam * r)) (Ioo p 1) := by
      intro r hr
      have hb : (r + 1) / 2 < 1 := by linarith [hr.2]
      have h1 : Icc p ((r + 1) / 2) ∈ nhds r :=
        Icc_mem_nhds hr.1 (by linarith [hr.2])
      exact ((contOn hl hκ hb).continuousAt h1).continuousWithinAt
    have hmem : Ioo p 1 ∈ nhds x := Ioo_mem_nhds h hx
    have hF : HasDerivAt (fun z => ∫ r in p..z, qt lam κ r / (lam * r))
        (qt lam κ x / (lam * x)) x := by
      refine integral_hasDerivAt_right (integrable_g hl hκ le_rfl h.le hx)
        (hcont.stronglyMeasurableAtFilter isOpen_Ioo x ⟨h, hx⟩)
        (hcont.continuousAt hmem)
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    show g lam κ z = _
    unfold g; rw [← hpd, max_eq_right (le_of_lt hz)]

/-- A function crosses a level with nonzero derivative only countably often. -/
lemma countable_crossings (f : ℝ → ℝ) (c : ℝ) :
    {t | f t = c ∧ ∃ d, d ≠ 0 ∧ HasDerivAt f d t}.Countable := by
  set s := {t | f t = c ∧ ∃ d, d ≠ 0 ∧ HasDerivAt f d t}
  have : DiscreteTopology s := by
    refine discreteTopology_iff_isOpen_singleton.2 (fun ⟨t, ht⟩ => ?_)
    obtain ⟨hc, d, hd, hder⟩ := ht
    have h := hder.eventually_ne (c := c) hd
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨U, hU, hUo, htU⟩ := _root_.eventually_nhds_iff.1 h
    refine isOpen_induced_iff.2 ⟨U, hUo, ?_⟩
    ext ⟨z, hz⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hzU
      by_contra hzt
      exact hU z hzU hzt hz.1
    · rintro rfl; exact htU
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- **Integrated drift theorem.** -/
theorem integrated_drift (hl : 0 < lam) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {r X : ℝ} (hr : r < 1)
    (hX : 0 ≤ X) {ρ u y : ℝ → ℝ}
    (hρac : AbsolutelyContinuousOnInterval ρ 0 X) (huac : AbsolutelyContinuousOnInterval u 0 X)
    (hyi : IntervalIntegrable y volume 0 X)
    (hρ : ∀ t ∈ Icc 0 X, 0 < ρ t ∧ ρ t < 1) (hu : ∀ t ∈ Icc 0 X, 0 ≤ u t)
    (hρ0 : ρ 0 ≤ r) (hu0 : u 0 ≤ 1 / 2)
    (hode : ∀ᵐ t, t ∈ Icc 0 X →
      HasDerivAt ρ (1 - ρ t - lam * y t * ρ t) t ∧
      HasDerivAt u (-2 * u t + lam * y t * (ρ t) ^ 2) t ∧
      0 ≤ y t ∧
      (1 ≤ y t ∨ 1 ≤ (y t) ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u t / lam))) :
    κ * X - (-(g lam κ r) + (1 / (1 + 2 * (1 / (1 + lam * κ)))
        / (lam * (1 / (1 + lam * κ)) ^ 2)) / 2)
      ≤ ∫ t in (0:ℝ)..X, y t := by
  have hp := p_pos hl hκ
  have hp1 := p_lt_one hl hκ
  set p := 1 / (1 + lam * κ) with hpd
  set m := 1 / (1 + 2 * p) / (lam * p ^ 2) with hmd
  set us := p * (1 - p) / 2 with husd
  have hm0 : 0 ≤ m := by rw [hmd]; positivity
  have hus0 : 0 ≤ us := by
    rw [husd]; have := mul_nonneg hp.le (show 0 ≤ 1 - p by linarith); linarith
  set V : ℝ → ℝ := fun t => g lam κ (ρ t) - m * (max (u t) us - us) with hVd
  have huIcc : uIcc 0 X = Icc 0 X := uIcc_of_le hX
  -- `ρ` stays below a number `< 1`
  obtain ⟨tM, htM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hX)
    (huIcc ▸ hρac.continuousOn)
  have hb1 : ρ tM < 1 := (hρ tM htM).2
  -- `V` is absolutely continuous
  have hgac : AbsolutelyContinuousOnInterval (fun t => g lam κ (ρ t)) 0 X := by
    obtain ⟨C, hC⟩ := g_lipschitz hl hκ hb1
    exact hC.comp_absolutelyContinuousOnInterval (fun t ht => hmax (huIcc ▸ ht)) hρac
  have hmaxlip : LipschitzWith 1 (fun z : ℝ => max z us) :=
    LipschitzWith.id.max_const us
  have hmac : AbsolutelyContinuousOnInterval (fun t => max (u t) us) 0 X :=
    hmaxlip.comp_absolutelyContinuousOnInterval huac
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => us) 0 X :=
    ((LipschitzWith.const us : LipschitzWith 0 (fun _ : ℝ => us)).lipschitzOnWith
      (s := uIcc 0 X)).absolutelyContinuousOnInterval
  have hVac : AbsolutelyContinuousOnInterval V 0 X :=
    hgac.sub ((hmac.sub hconst).const_mul m)
  -- the a.e. inequality
  have h1 := (countable_crossings ρ p).ae_notMem volume
  have h2 := (countable_crossings u us).ae_notMem volume
  have hae : ∀ᵐ t, t ∈ Icc 0 X → κ - y t ≤ deriv V t := by
    filter_upwards [hode, h1, h2] with t ht hnρ hnu htI
    obtain ⟨hdρ, hdu, hy, hsafe⟩ := ht htI
    obtain ⟨hρpos, hρlt⟩ := hρ t htI
    replace hdρ : HasDerivAt ρ (1 - ρ t - lam * ρ t * y t) t := by
      rwa [show lam * ρ t * y t = lam * y t * ρ t by ring]
    set dρ := 1 - ρ t - lam * ρ t * y t with hdρd
    set du := -2 * u t + lam * y t * (ρ t) ^ 2 with hdud
    set qq : ℝ := if ρ t ≤ p then 0
      else 1 - 2 * (1 / (1 + 2 * p)) / ((1 - ρ t) / (lam * ρ t * κ)) ^ 3
        - 1 / (1 + 2 * p) * (ρ t / p) ^ 2 with hqq
    have hG : HasDerivAt (fun s => g lam κ (ρ s)) (qq / (lam * ρ t) * dρ) t := by
      by_cases hc : ρ t = p
      · have h0 : dρ = 0 := by
          by_contra h0
          exact hnρ ⟨hc, dρ, h0, hdρ⟩
        have h00 : qq / (lam * ρ t) * dρ = 0 := by rw [h0, mul_zero]
        rw [h00]
        obtain ⟨C, hC⟩ := g_lipschitz hl hκ (b := (p + 1) / 2) (by linarith)
        have hd0 : HasDerivAt ρ 0 t := h0 ▸ hdρ
        have hnear : ∀ᶠ s in nhds t, ρ s ∈ Iic ((p + 1) / 2) := by
          have := hd0.continuousAt.eventually
            (Iio_mem_nhds (show ρ t < (p + 1) / 2 by rw [hc]; linarith))
          exact this.mono (fun s hs => le_of_lt hs)
        rw [hasDerivAt_iff_isLittleO] at hd0 ⊢
        simp only [smul_zero, sub_zero] at hd0 ⊢
        refine Asymptotics.IsBigO.trans_isLittleO ?_ hd0
        refine Asymptotics.IsBigO.of_bound (C : ℝ) (hnear.mono (fun s hs => ?_))
        have := hC.dist_le_mul _ hs _ (show ρ t ∈ Iic ((p + 1) / 2) by
          rw [hc]; exact le_of_lt (show p < (p + 1) / 2 by linarith))
        simpa only [dist_eq_norm] using this
      · have hg := (g_hasDerivAt hl hκ hρlt (hpd ▸ hc)).comp t hdρ
        rw [← hpd] at hg
        have e : (if ρ t ≤ p then (0:ℝ) else qt lam κ (ρ t) / (lam * ρ t)) = qq / (lam * ρ t) := by
          rw [hqq]; unfold qt; rw [← hpd]
          split_ifs
          · rw [zero_div]
          · have : lam * ρ t * κ / (1 - ρ t) = ((1 - ρ t) / (lam * ρ t * κ))⁻¹ := by
              rw [inv_div]
            rw [this, inv_pow, ← div_eq_mul_inv]
        rw [e] at hg
        exact hg
    have hM : HasDerivAt (fun s => max (u s) us) (if us < u t then du else 0) t := by
      rcases lt_trichotomy (u t) us with h | h | h
      · rw [if_neg (not_lt.2 h.le)]
        refine (hasDerivAt_const t us).congr_of_eventuallyEq ?_
        filter_upwards [hdu.continuousAt.eventually (Iio_mem_nhds h)] with s hs
        exact max_eq_right (le_of_lt hs)
      · have h0 : du = 0 := by
          by_contra h0
          exact hnu ⟨h, du, h0, hdu⟩
        rw [if_neg (not_lt.2 h.le)]
        have hd0 : HasDerivAt u 0 t := h0 ▸ hdu
        rw [hasDerivAt_iff_isLittleO] at hd0 ⊢
        simp only [smul_zero, sub_zero] at hd0 ⊢
        refine Asymptotics.IsBigO.trans_isLittleO ?_ hd0
        refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall (fun s => ?_))
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_max_sub_max_le_abs _ _ _
      · rw [if_pos h]
        refine hdu.congr_of_eventuallyEq ?_
        filter_upwards [hdu.continuousAt.eventually (Ioi_mem_nhds h)] with s hs
        exact max_eq_left (le_of_lt hs)
    have hV : HasDerivAt V (qq / (lam * ρ t) * dρ - m * (if us < u t then du else 0)) t :=
      hG.sub ((hM.sub_const us).const_mul m)
    have key := DriftInequality.differential_inequality_all (lam := lam) (κ := κ) (ρ := ρ t)
      (u := u t) (y := y t) hl hκ hκ1 hρpos hρlt (hu t htI) hy hsafe
    simp only at key
    rw [← hpd] at key
    have key' : κ ≤ y t + (qq / (lam * ρ t) * dρ - m * (if us < u t then du else 0)) := key
    rw [hV.deriv]; linarith
  -- integrate
  have hint := hVac.integral_deriv_eq_sub
  have hmono : ∫ t in (0:ℝ)..X, (κ - y t) ≤ ∫ t in (0:ℝ)..X, deriv V t := by
    refine integral_mono_ae_restrict hX (intervalIntegrable_const.sub hyi)
      hVac.intervalIntegrable_deriv ?_
    exact (ae_restrict_iff' measurableSet_Icc).2 hae
  rw [intervalIntegral.integral_sub intervalIntegrable_const hyi, intervalIntegral.integral_const,
    hint, sub_zero, smul_eq_mul] at hmono
  -- ends
  have hVX : V X ≤ 0 := by
    have h1 := g_nonpos hl hκ (hρ X ⟨hX, le_rfl⟩).2
    have h2 : 0 ≤ max (u X) us - us := by
      have := le_max_right (u X) us; linarith
    have h3 := mul_nonneg hm0 h2
    simp only [hVd]; linarith
  have hV0 : g lam κ r - m / 2 ≤ V 0 := by
    have h1 := g_anti hl hκ hρ0 hr
    have h2 : max (u 0) us - us ≤ 1 / 2 := by
      have := max_le hu0 (show us ≤ 1 / 2 by
        rw [husd]; nlinarith [mul_nonneg hp.le hp.le, show p * (1 - p) ≤ 1 by nlinarith [sq_nonneg p]])
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hm0
    simp only [hVd]; linarith
  have e : X * κ = κ * X := mul_comm _ _
  linarith

/-- An absolutely continuous function with nonpositive derivative a.e. does not increase. -/
lemma le_of_ac_deriv_nonpos {f : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X)
    (hf : AbsolutelyContinuousOnInterval f 0 X)
    (h : ∀ᵐ t, t ∈ Icc 0 X → ∃ d ≤ 0, HasDerivAt f d t) : f X ≤ f 0 := by
  have h1 := hf.integral_deriv_eq_sub
  have h2 : ∫ t in (0:ℝ)..X, deriv f t ≤ ∫ _ in (0:ℝ)..X, (0:ℝ) := by
    refine integral_mono_ae_restrict hX hf.intervalIntegrable_deriv intervalIntegrable_const ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (h.mono (fun t ht htI => ?_))
    obtain ⟨d, hd, hder⟩ := ht htI
    rw [hder.deriv]; exact hd
  rw [intervalIntegral.integral_zero] at h2
  linarith

/-- Comparison: `f' ≤ b (a - f)` a.e. gives `f X - a ≤ (f 0 - a) e^{-bX}`. -/
lemma relax {f : ℝ → ℝ} {X a b : ℝ} (hX : 0 ≤ X)
    (hf : AbsolutelyContinuousOnInterval f 0 X)
    (h : ∀ᵐ t, t ∈ Icc 0 X → ∃ d ≤ b * (a - f t), HasDerivAt f d t) :
    f X - a ≤ (f 0 - a) * Real.exp (-(b * X)) := by
  have hexp : AbsolutelyContinuousOnInterval (fun t => Real.exp (b * t)) 0 X :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hsub : AbsolutelyContinuousOnInterval (fun t => f t - a) 0 X :=
    hf.sub ((LipschitzWith.const a : LipschitzWith 0 (fun _ : ℝ => a)).lipschitzOnWith
      (s := uIcc 0 X)).absolutelyContinuousOnInterval
  have hmono := le_of_ac_deriv_nonpos (f := fun t => (f t - a) * Real.exp (b * t)) hX
    (hsub.mul hexp) (h.mono (fun t ht htI => by
      obtain ⟨d, hd, hder⟩ := ht htI
      have he : HasDerivAt (fun t => Real.exp (b * t)) (Real.exp (b * t) * b) t := by
        simpa using ((hasDerivAt_id t).const_mul b).exp
      refine ⟨d * Real.exp (b * t) + (f t - a) * (Real.exp (b * t) * b), ?_,
        (hder.sub_const a).mul he⟩
      have := mul_nonpos_of_nonpos_of_nonneg
        (show d - b * (a - f t) ≤ 0 by linarith) (Real.exp_pos (b * t)).le
      nlinarith))
  simp only [mul_zero, Real.exp_zero, mul_one] at hmono
  have := mul_le_mul_of_nonneg_right hmono (Real.exp_pos (-(b * X))).le
  rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this

/-- Translation preserves absolute continuity. -/
lemma ac_shift {f : ℝ → ℝ} {X : ℝ} (hX : 1 ≤ X) (hf : AbsolutelyContinuousOnInterval f 1 X) :
    AbsolutelyContinuousOnInterval (fun t => f (t + 1)) 0 (X - 1) := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  obtain ⟨n, I⟩ := E
  have hm : ∀ t ∈ uIcc 0 (X - 1), t + 1 ∈ uIcc 1 X := by
    intro t ht
    rw [uIcc_of_le (by linarith : (0:ℝ) ≤ X - 1)] at ht
    rw [uIcc_of_le hX]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := h (n, fun i => ((I i).1 + 1, (I i).2 + 1)) ?_ ?_
  · simpa using this
  · refine ⟨fun i hi => ⟨hm _ (hE.1 i hi).1, hm _ (hE.1 i hi).2⟩, ?_⟩
    intro i hi j hj hij
    have hd := hE.2 hi hj hij
    simp only [Function.onFun] at hd ⊢
    have e : ∀ a b : ℝ, uIoc (a + 1) (b + 1) = (fun x => x - 1) ⁻¹' uIoc a b := by
      intro a b
      ext x
      simp only [uIoc, mem_Ioc, mem_preimage, min_add_add_right, max_add_add_right]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [e, e]
    exact hd.preimage _
  · simpa [dist_add_right] using hlen

/-- A universal lower bound for the pace under the safety rule. -/
noncomputable def y0 (lam κ : ℝ) : ℝ :=
  min 1 (Real.sqrt ((1 + lam * κ) ^ 2 / (κ ^ 3 * lam)))⁻¹

/-- The bound on `ρ 1`. -/
noncomputable def rmax (lam κ : ℝ) : ℝ :=
  1 / (1 + lam * y0 lam κ)
    + (1 - 1 / (1 + lam * y0 lam κ)) * Real.exp (-(1 + lam * y0 lam κ))

/-- **Start-up removed.** The constant depends only on `λ, κ`: no bound on the initial `ρ` other
than `ρ 0 < 1` is needed. -/
theorem integrated_drift_uniform (hl : 0 < lam) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {X : ℝ}
    (hX : 1 ≤ X) {ρ u y : ℝ → ℝ}
    (hρac : AbsolutelyContinuousOnInterval ρ 0 X) (huac : AbsolutelyContinuousOnInterval u 0 X)
    (hyi : IntervalIntegrable y volume 0 X)
    (hρ : ∀ t ∈ Icc 0 X, 0 < ρ t ∧ ρ t < 1) (hu00 : 0 ≤ u 0)
    (hw0 : u 0 + (ρ 0) ^ 2 / 2 ≤ 1 / 2)
    (hode : ∀ᵐ t, t ∈ Icc 0 X →
      HasDerivAt ρ (1 - ρ t - lam * y t * ρ t) t ∧
      HasDerivAt u (-2 * u t + lam * y t * (ρ t) ^ 2) t ∧
      0 ≤ y t ∧
      (1 ≤ y t ∨ 1 ≤ (y t) ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u t / lam))) :
    κ * X - (κ + (-(g lam κ (rmax lam κ)) + (1 / (1 + 2 * (1 / (1 + lam * κ)))
        / (lam * (1 / (1 + lam * κ)) ^ 2)) / 2))
      ≤ ∫ t in (0:ℝ)..X, y t := by
  have hX0 : (0:ℝ) ≤ X := by linarith
  have h01 : uIcc (0:ℝ) 1 ⊆ uIcc 0 X := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hX0]; exact Icc_subset_Icc le_rfl hX
  have h1X : uIcc (1:ℝ) X ⊆ uIcc 0 X := by
    rw [uIcc_of_le hX, uIcc_of_le hX0]; exact Icc_subset_Icc zero_le_one le_rfl
  have hsq : AbsolutelyContinuousOnInterval (fun t => (ρ t) ^ 2 / 2) 0 X := by
    have h := (hρac.mul hρac).const_mul (1 / 2)
    have e : (fun t => (ρ t) ^ 2 / 2) = (fun t => 1 / 2 * (ρ t * ρ t)) := by
      funext t; ring
    rw [e]; exact h
  have hwac : AbsolutelyContinuousOnInterval (fun t => u t + (ρ t) ^ 2 / 2) 0 X := huac.add hsq
  -- `u ≥ 0`
  have hu : ∀ x ∈ Icc (0:ℝ) X, 0 ≤ u x := by
    intro x hx
    have hsub : uIcc 0 x ⊆ uIcc 0 X := by
      rw [uIcc_of_le hx.1, uIcc_of_le hX0]; exact Icc_subset_Icc le_rfl hx.2
    have h := relax (f := fun t => -u t) (a := 0) (b := 2) hx.1 (huac.neg.mono hsub) (by
      filter_upwards [hode] with t ht htI
      have htX : t ∈ Icc 0 X := ⟨htI.1, htI.2.trans hx.2⟩
      obtain ⟨-, hdu, hy0', -⟩ := ht htX
      refine ⟨_, ?_, hdu.neg⟩
      have := mul_nonneg (mul_nonneg hl.le hy0') (sq_nonneg (ρ t))
      linarith)
    have h2 := mul_nonneg hu00 (Real.exp_pos (-(2 * x))).le
    nlinarith
  -- `u ≤ 1/2`
  have hu2 : ∀ x ∈ Icc (0:ℝ) X, u x ≤ 1 / 2 := by
    intro x hx
    have hsub : uIcc 0 x ⊆ uIcc 0 X := by
      rw [uIcc_of_le hx.1, uIcc_of_le hX0]; exact Icc_subset_Icc le_rfl hx.2
    have h := relax (a := 1 / 2) (b := 2) hx.1 (hwac.mono hsub) (by
      filter_upwards [hode] with t ht htI
      have htX : t ∈ Icc 0 X := ⟨htI.1, htI.2.trans hx.2⟩
      obtain ⟨hdρ, hdu, -, -⟩ := ht htX
      refine ⟨_, ?_, hdu.add ((hdρ.pow 2).div_const 2)⟩
      have := (hρ t htX).2
      norm_num
      nlinarith)
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      (show u 0 + (ρ 0) ^ 2 / 2 - 1 / 2 ≤ 0 by linarith) (Real.exp_pos (-(2 * x))).le
    nlinarith [sq_nonneg (ρ x)]
  -- pace bound and `ρ 1 ≤ rmax`
  have hy00 : 0 ≤ y0 lam κ := le_min zero_le_one (inv_nonneg.2 (Real.sqrt_nonneg _))
  set b := 1 + lam * y0 lam κ with hbd
  have hb : 1 ≤ b := by
    have := mul_nonneg hl.le hy00; linarith
  have hb0 : 0 < b := by linarith
  have hy : ∀ t ∈ Icc (0:ℝ) X, 0 ≤ y t →
      (1 ≤ y t ∨ 1 ≤ (y t) ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u t / lam)) →
      y0 lam κ ≤ y t := by
    intro t ht hy0' h
    rcases h with h | h
    · exact (min_le_left _ _).trans h
    · refine (min_le_right _ _).trans ?_
      set c := (1 + lam * κ) ^ 2 / (κ ^ 3 * lam) with hc
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      have h2 : 2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u t / lam = c * (2 * u t) := by
        rw [hc]; field_simp
      have h3 : c * (2 * u t) ≤ c := by
        have := mul_le_mul_of_nonneg_left (show 2 * u t ≤ 1 by linarith [hu2 t ht]) hc0
        linarith
      have h4 : 1 ≤ (y t * Real.sqrt c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc0]
        rw [h2] at h
        exact h.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
      have h5 : 1 ≤ y t * Real.sqrt c := by
        have := mul_nonneg hy0' (Real.sqrt_nonneg c)
        nlinarith
      have hs : 0 < Real.sqrt c := by
        rcases (Real.sqrt_nonneg c).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', mul_zero] at h5; linarith
      rw [inv_eq_one_div, div_le_iff₀ hs]; exact h5
  have hρ1 : ρ 1 ≤ rmax lam κ := by
    have h := relax (a := 1 / b) (b := b) zero_le_one (hρac.mono h01) (by
      filter_upwards [hode] with t ht htI
      have htX : t ∈ Icc 0 X := ⟨htI.1, htI.2.trans hX⟩
      obtain ⟨hdρ, -, hy0', hsafe⟩ := ht htX
      refine ⟨_, ?_, hdρ⟩
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hy t htX hy0' hsafe) hl.le) (hρ t htX).1.le
      have e : b * (1 / b - ρ t) = 1 - ρ t - lam * y0 lam κ * ρ t := by
        rw [mul_sub, mul_one_div_cancel hb0.ne', hbd]; ring
      linarith)
    have h2 : (ρ 0 - 1 / b) * Real.exp (-(b * 1)) ≤ (1 - 1 / b) * Real.exp (-(b * 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [(hρ 0 ⟨le_rfl, hX0⟩).2]) (Real.exp_pos _).le
    rw [mul_one] at h2 h
    unfold rmax; rw [← hbd]; linarith
  have hrm : rmax lam κ < 1 := by
    unfold rmax; rw [← hbd]
    have h1 : 0 ≤ 1 - 1 / b := by
      have := (div_le_one hb0).2 hb; linarith
    have h2 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rcases h1.lt_or_eq with h | h
    · have := mul_lt_mul_of_pos_left h2 h; linarith
    · rw [← h, zero_mul]; have : 1 / b = 1 := by linarith
      rw [this]; 
      exfalso
      have hb1 : b = 1 := by
        rw [div_eq_one_iff_eq hb0.ne'] at this; exact this.symm
      have : 0 < y0 lam κ := by
        refine lt_min one_pos (inv_pos.2 (Real.sqrt_pos.2 ?_))
        have := mul_pos hl hκ
        positivity
      have := mul_pos hl this
      linarith
  -- shift to `[1, X]`
  have hshift : ∀ {f : ℝ → ℝ}, AbsolutelyContinuousOnInterval f 0 X →
      AbsolutelyContinuousOnInterval (fun t => f (t + 1)) 0 (X - 1) := by
    intro f hf
    have h := (hf.mono h1X)
    exact ac_shift hX h
  have hmem : ∀ t ∈ Icc (0:ℝ) (X - 1), t + 1 ∈ Icc 0 X := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hode' : ∀ᵐ t, t ∈ Icc 0 (X - 1) →
      HasDerivAt (fun t => ρ (t + 1)) (1 - ρ (t + 1) - lam * y (t + 1) * ρ (t + 1)) t ∧
      HasDerivAt (fun t => u (t + 1)) (-2 * u (t + 1) + lam * y (t + 1) * (ρ (t + 1)) ^ 2) t ∧
      0 ≤ y (t + 1) ∧
      (1 ≤ y (t + 1) ∨ 1 ≤ (y (t + 1)) ^ 2
        * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u (t + 1) / lam)) := by
    filter_upwards [(measurePreserving_add_right volume (1:ℝ)).quasiMeasurePreserving.ae hode]
      with t ht htI
    obtain ⟨h1, h2, h3, h4⟩ := ht (hmem t htI)
    exact ⟨h1.comp_add_const t 1, h2.comp_add_const t 1, h3, h4⟩
  have hy1X : IntervalIntegrable y volume 1 X := hyi.mono_set h1X
  have hy01 : IntervalIntegrable y volume 0 1 := hyi.mono_set h01
  have hyi' : IntervalIntegrable (fun t => y (t + 1)) volume 0 (X - 1) := by
    have := hy1X.comp_add_right 1
    simpa using this
  have h1mem : (1:ℝ) ∈ Icc 0 X := ⟨zero_le_one, hX⟩
  have main := integrated_drift hl hκ hκ1 (r := rmax lam κ) (X := X - 1) hrm (by linarith)
    (ρ := fun t => ρ (t + 1)) (u := fun t => u (t + 1)) (y := fun t => y (t + 1))
    (hshift hρac) (hshift huac) hyi' (fun t ht => hρ _ (hmem t ht))
    (fun t ht => hu _ (hmem t ht)) (by simpa using hρ1) (by simpa using hu2 1 h1mem) hode'
  rw [intervalIntegral.integral_comp_add_right y 1, zero_add, sub_add_cancel] at main
  have hfirst : 0 ≤ ∫ t in (0:ℝ)..1, y t := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (hode.mono (fun t ht htI => ?_))
    exact (ht ⟨htI.1, htI.2.trans hX⟩).2.2.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals hy01 hy1X
  linarith

/-- Non-vacuity and sharpness: the steady state at pace `κ` satisfies every hypothesis. -/
theorem steady_state (hl : 0 < lam) (hκ : 0 < κ) :
    let p := 1 / (1 + lam * κ)
    let us := p * (1 - p) / 2
    (0 < p ∧ p < 1) ∧ 0 ≤ us ∧ us + p ^ 2 / 2 ≤ 1 / 2 ∧ 1 - p - lam * κ * p = 0 ∧
      -2 * us + lam * κ * p ^ 2 = 0 ∧ 1 ≤ κ ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * us / lam) := by
  intro p us
  have hp := p_pos hl hκ
  have hp1 := p_lt_one hl hκ
  have h1l : 0 < 1 + lam * κ := by have := mul_pos hl hκ; positivity
  refine ⟨⟨hp, hp1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_nonneg hp.le (show 0 ≤ 1 - p by simp only [p]; linarith)
    simp only [us]; linarith
  · have : p * (1 - p) / 2 + p ^ 2 / 2 = p / 2 := by ring
    simp only [us]; rw [this]; simp only [p]; linarith
  · simp only [p]; field_simp; ring
  · simp only [us, p]; field_simp; ring
  · refine le_of_eq ?_
    simp only [us, p]; field_simp; ring

end DriftIntegrated
