import Mathlib

/-!
# The monotone-kernel inequality and the alive-or-excluded bound

If at almost every time either `v ≥ 0` or a nonincreasing-kernel average of the past of `v` is positive, then the
primitive of `v` stays nonnegative (`monotone_kernel`). `price_bound` is the consequence for a nonnegative pace.
Paces are integrable functions of log-dose.
-/

open MeasureTheory Set intervalIntegral Filter Topology

noncomputable section
namespace MonotoneKernel

/-- Monotone-kernel inequality: if the primitive of `v` is minimal at `t`, then weighting `v`
by a kernel that increases towards `t` can only lower the integral below the oldest weight. -/
lemma kernel_le {g v : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t) (hg : Monotone g) (hga : g a = 0)
    (hv : IntervalIntegrable v volume a t)
    (hmin : ∀ r ∈ Icc a t, ∫ s in r..t, v s ≤ 0) :
    ∫ r in a..t, g r * v r ≤ 0 := by
  set μ := volume.restrict (Ioc a t) with hμ
  set ν := volume.restrict (Ioc (0:ℝ) (g t)) with hν
  have hv' : Integrable v μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).1 hv
  -- the layer-cake integrand
  set F : ℝ → ℝ → ℝ := fun r l => {p : ℝ × ℝ | p.2 < g p.1}.indicator (fun p => v p.1) (r, l)
    with hF
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
    measurableSet_lt measurable_snd (hg.measurable.comp measurable_fst)
  have hFint : Integrable (Function.uncurry F) (μ.prod ν) := by
    have h1 : Integrable (fun p : ℝ × ℝ => v p.1) (μ.prod ν) := hv'.comp_fst ν
    exact h1.indicator hS
  have hswap := integral_integral_swap hFint
  have hleft : ∫ r, (∫ l, F r l ∂ν) ∂μ = ∫ r in a..t, g r * v r := by
    rw [integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
    have h0 : 0 ≤ g r := hga ▸ hg hr.1.le
    have h1 : g r ≤ g t := hg hr.2
    have e : (fun l => F r l) = (Iio (g r)).indicator (fun _ => v r) := by
      funext l; simp [hF, indicator, mem_Iio]
    rw [e, MeasureTheory.integral_indicator measurableSet_Iio, hν, Measure.restrict_restrict measurableSet_Iio]
    have : Iio (g r) ∩ Ioc 0 (g t) = Ioo 0 (g r) := by
      ext l; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨h, h', h.le.trans h1⟩
    rw [this, setIntegral_const]
    simp [h0]
  have hright : ∫ l, (∫ r, F r l ∂μ) ∂ν ≤ 0 := by
    refine integral_nonpos (fun l => ?_)
    have e : (fun r => F r l) = {r | l < g r}.indicator v := by
      funext r; simp [hF, indicator]
    have hm : MeasurableSet {r | l < g r} := measurableSet_lt measurable_const hg.measurable
    show ∫ r, F r l ∂μ ≤ 0
    rw [e, MeasureTheory.integral_indicator hm, hμ, Measure.restrict_restrict hm]
    set E := {r | l < g r} ∩ Ioc a t with hE
    rcases E.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    have hbdd : BddBelow E := ⟨a, fun r hr => hr.2.1.le⟩
    set c := sInf E with hc
    have hac : a ≤ c := le_csInf h (fun r hr => hr.2.1.le)
    have hct : c ≤ t := by
      obtain ⟨r, hr⟩ := h
      exact (csInf_le hbdd hr).trans hr.2.2
    have h1 : Ioc c t ⊆ E := by
      intro r hr
      obtain ⟨q, hq, hqr⟩ := exists_lt_of_csInf_lt h hr.1
      exact ⟨lt_of_lt_of_le hq.1 (hg hqr.le), lt_of_le_of_lt hac hr.1, hr.2⟩
    have h2 : E ⊆ Icc c t := fun r hr => ⟨csInf_le hbdd hr, hr.2.2⟩
    have h3 : E =ᵐ[volume] Ioc c t := by
      have hne : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx
      exact ⟨fun hxE => ⟨lt_of_le_of_ne (h2 hxE).1 hx.symm, (h2 hxE).2⟩, fun h => h1 h⟩
    rw [setIntegral_congr_set h3, ← integral_of_le hct]
    exact hmin c ⟨hac, hct⟩
  rw [← hleft, hswap]
  exact hright

/-- **Monotone-kernel inequality**: the kernel may vanish; strict convolution alternative. -/
theorem monotone_kernel {w v : ℝ → ℝ} {a b M0 : ℝ} (hab : a ≤ b)
    (hw : AntitoneOn w (Ici 0)) (hwnn : ∀ s, 0 ≤ s → 0 ≤ w s)
    (hv : IntervalIntegrable v volume a b) (hM : 0 ≤ M0)
    (h : ∀ᵐ t, t ∈ Ioc a b → 0 ≤ v t ∨ 0 < w (t - a) * M0 + ∫ r in a..t, w (t - r) * v r) :
    ∀ t ∈ Icc a b, 0 ≤ M0 + ∫ r in a..t, v r := by
  set N : ℝ → ℝ := fun t => M0 + ∫ r in a..t, v r with hN
  set A : ℝ → ℝ := fun t => ∫ r in a..t, |v r| with hA
  set P : ℝ → ℝ := fun t => min (N t) 0 with hP
  set k : ℝ → ℝ := fun t => sInf (P '' Icc a t) with hk
  have hIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hsub : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable v volume x y := by
    intro x y hx hy
    exact hv.mono_set (uIcc_subset_uIcc (hIcc ▸ hx) (hIcc ▸ hy))
  have haa : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hNc : ContinuousOn N (Icc a b) := by
    have := continuousOn_primitive_interval' hv (left_mem_uIcc)
    rw [hIcc] at this
    exact continuousOn_const.add this
  have hPc : ContinuousOn P (Icc a b) := fun x hx => (hNc x hx).min continuousWithinAt_const
  have hsubIcc : ∀ t ∈ Icc a b, Icc a t ⊆ Icc a b := fun t ht => Icc_subset_Icc le_rfl ht.2
  have hbdd : ∀ t ∈ Icc a b, BddBelow (P '' Icc a t) := fun t ht =>
    (isCompact_Icc.image_of_continuousOn (hPc.mono (hsubIcc t ht))).bddBelow
  have hne : ∀ t ∈ Icc a b, (P '' Icc a t).Nonempty := fun t ht =>
    ⟨_, mem_image_of_mem P (left_mem_Icc.2 ht.1)⟩
  have hkle : ∀ t ∈ Icc a b, ∀ s ∈ Icc a t, k t ≤ P s := fun t ht s hs =>
    csInf_le (hbdd t ht) (mem_image_of_mem P hs)
  have hk0 : ∀ t ∈ Icc a b, k t ≤ 0 := fun t ht =>
    (hkle t ht a (left_mem_Icc.2 ht.1)).trans (min_le_right _ _)
  have hka : k a = 0 := by
    have : P a = 0 := by simp [hP, hN, hM]
    simp [hk, this]
  have hanti : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → k y ≤ k x := by
    intro x y hx hy hxy
    exact csInf_le_csInf (hbdd y hy) (hne x hx) (image_mono (Icc_subset_Icc le_rfl hxy))
  -- modulus of continuity of the running minimum
  have hNA : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → N x - (A y - A x) ≤ N y := by
    intro x y hx hy hxy
    have h1 : N y - N x = ∫ r in x..y, v r := by
      simp only [hN]
      rw [← integral_add_adjacent_intervals (hsub a x haa hx) (hsub x y hx hy)]; ring
    have h2 : A y - A x = ∫ r in x..y, |v r| := by
      simp only [hA]
      rw [← integral_add_adjacent_intervals (hsub a x haa hx).abs (hsub x y hx hy).abs]; ring
    have h3 := abs_integral_le_integral_abs (f := v) (μ := volume) hxy
    have h4 := neg_abs_le (∫ r in x..y, v r)
    linarith
  have hAmono : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → A x ≤ A y := by
    intro x y hx hy hxy
    have h2 : A y - A x = ∫ r in x..y, |v r| := by
      simp only [hA]
      rw [← integral_add_adjacent_intervals (hsub a x haa hx).abs (hsub x y hx hy).abs]; ring
    have : 0 ≤ ∫ r in x..y, |v r| := integral_nonneg hxy (fun _ _ => abs_nonneg _)
    linarith
  have hmod : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → k x - (A y - A x) ≤ k y := by
    intro x y hx hy hxy
    refine le_csInf (hne y hy) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ Icc a b := hsubIcc y hy hs
    rcases le_or_gt s x with hsx | hsx
    · have := hkle x hx s ⟨hs.1, hsx⟩
      have := hAmono x y hx hy hxy
      linarith
    · have h1 := hNA x s hx hsI hsx.le
      have h2 := hAmono s y hsI hy hs.2
      have h3 := hAmono x y hx hy hxy
      have h4 := hkle x hx x ⟨hx.1, le_rfl⟩
      have h5 : k x ≤ N x := h4.trans (min_le_left _ _)
      have h6 := hk0 x hx
      exact le_min (by linarith) (by linarith)
  have hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (k x) (k y) ≤ dist (A x) (A y) := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have h1 := hanti x y hx hy hxy
      have h2 := hmod x y hx hy hxy
      have h3 := hAmono x y hx hy hxy
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := hanti y x hy hx hxy
      have h2 := hmod y x hy hx hxy
      have h3 := hAmono y x hy hx hxy
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hAac : AbsolutelyContinuousOnInterval A a b :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hv.abs left_mem_uIcc
  have hkac : AbsolutelyContinuousOnInterval k a b := by
    rw [absolutelyContinuousOnInterval_iff] at hAac ⊢
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hAac ε hε
    refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (H E hE hlen)⟩
    refine Finset.sum_le_sum (fun i hi => ?_)
    have := hE.1 i hi
    exact hdist _ (hIcc ▸ this.1) _ (hIcc ▸ this.2)
  -- the derivative of the running minimum is nonnegative almost everywhere
  have hv_ae : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun x => ∫ r in a..x, v r) (v t) t := by
    filter_upwards [hv.ae_hasDerivAt_integral] with t ht htm
    exact ht htm a left_mem_uIcc
  have hb' : ∀ᵐ t : ℝ, t ≠ b := by
    simp [ae_iff, measure_singleton]
  have hder : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ k t → 0 ≤ deriv k t := by
    filter_upwards [h, hv_ae] with t ht htv htI hkd
    have htm : t ∈ Icc a b := Ioo_subset_Icc_self htI
    have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds htI.1 htI.2
    have hNd : HasDerivAt N (v t) t := (htv (hIcc ▸ htm)).const_add M0
    have hkP : k t ≤ P t := hkle t htm t ⟨htm.1, le_rfl⟩
    rcases lt_or_eq_of_le hkP with hlt | heq
    · -- strictly above the running minimum: locally constant
      have hPt : ContinuousAt P t := hPc.continuousAt hnhds
      set m := (k t + P t) / 2 with hm
      have hm1 : k t < m := by rw [hm]; linarith
      have hm2 : m < P t := by rw [hm]; linarith
      have hev : ∀ᶠ s in 𝓝 t, m < P s := hPt.eventually (lt_mem_nhds hm2)
      obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 (hev.and hnhds)
      -- a left neighbour
      set t0 := max a (t - e/2) with ht0
      have ht0t : t0 < t := max_lt htI.1 (by linarith)
      have ht0I : t0 ∈ Icc a b := ⟨le_max_left _ _, ht0t.le.trans htm.2⟩
      have hkey : ∀ x ∈ Ioo t0 (min b (t + e/2)), k x = k t0 := by
        intro x hx
        have hxI : x ∈ Icc a b :=
          ⟨ht0I.1.trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
        have hbig : ∀ s ∈ Icc t0 x, m < P s := by
          intro s hs
          refine (H ?_).1
          have h1 : t - e/2 ≤ s := (le_max_right _ _).trans hs.1
          have h2 : s ≤ t + e/2 := hs.2.trans (hx.2.le.trans (min_le_right _ _))
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have htx : t ∈ Ioo t0 (min b (t + e/2)) := ⟨ht0t, lt_min htI.2 (by linarith)⟩
        have hbigt : ∀ s ∈ Icc t0 t, m < P s := by
          intro s hs
          refine (H ?_).1
          have h1 : t - e/2 ≤ s := (le_max_right _ _).trans hs.1
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2]
        have hk0m : k t0 < m := by
          by_contra hcon
          push Not at hcon
          have : m ≤ k t := by
            refine le_csInf (hne t htm) ?_
            rintro _ ⟨s, hs, rfl⟩
            rcases le_or_gt s t0 with h' | h'
            · exact hcon.trans (hkle t0 ht0I s ⟨hs.1, h'⟩)
            · exact (hbigt s ⟨h'.le, hs.2⟩).le
          linarith
        refine le_antisymm (hanti t0 x ht0I hxI hx.1.le) ?_
        refine le_csInf (hne x hxI) ?_
        rintro _ ⟨s, hs, rfl⟩
        rcases le_or_gt s t0 with h' | h'
        · exact hkle t0 ht0I s ⟨hs.1, h'⟩
        · exact (hk0m.trans (hbig s ⟨h'.le, hs.2⟩)).le
      have hconst : k =ᶠ[𝓝 t] fun _ => k t0 := by
        refine eventually_of_mem (Ioo_mem_nhds ht0t (lt_min htI.2 (by linarith))) hkey
      rw [hconst.deriv_eq]; simp
    · rcases lt_or_ge (N t) 0 with hneg | hpos
      · -- at a strictly negative running minimum
        have hPN : P t = N t := min_eq_left hneg.le
        have hmin : ∀ s ∈ Icc a t, N t ≤ N s := by
          intro s hs
          have := hkle t htm s hs
          rw [heq, hPN] at this
          exact this.trans (min_le_left _ _)
        have hvt : 0 ≤ v t := by
          rcases ht ⟨htI.1, htI.2.le⟩ with h1 | h1
          · exact h1
          exfalso
          set w' : ℝ → ℝ := fun s => w (max s 0) with hw'
          have hw'a : Antitone w' := fun p q hpq =>
            hw (mem_Ici.2 (le_max_right p 0)) (mem_Ici.2 (le_max_right q 0)) (max_le_max hpq le_rfl)
          set g : ℝ → ℝ := fun r => w' (t - r) - w' (t - a) with hg
          have hgm : Monotone g := fun p q hpq => by
            simp only [hg]
            have := hw'a (show t - q ≤ t - p by linarith)
            linarith
          have hvat : IntervalIntegrable v volume a t := hsub a t haa htm
          have hk' := kernel_le (v := v) htm.1 hgm (by simp [hg]) hvat (by
            intro r hr
            have hrI := hsubIcc t htm hr
            have h2 := hmin r hr
            have h3 : N t - N r = ∫ s in r..t, v s := by
              simp only [hN]
              rw [← integral_add_adjacent_intervals (hsub a r haa hrI) (hsub r t hrI htm)]; ring
            linarith)
          have hw'int : IntervalIntegrable (fun r => w' (t - r)) volume a t := by
            refine Monotone.intervalIntegrable (fun p q hpq => hw'a (by linarith))
          have hprod : IntervalIntegrable (fun r => w' (t - r) * v r) volume a t := by
            have hbound : ∀ r ∈ uIoc a t, ‖w' (t - r)‖ ≤ w 0 := by
              intro r _
              have h0 : 0 ≤ w' (t - r) := hwnn _ (le_max_right _ _)
              rw [Real.norm_of_nonneg h0]
              exact hw self_mem_Ici (mem_Ici.2 (le_max_right (t - r) 0)) (le_max_right (t - r) 0)
            have hi := (intervalIntegrable_iff.1 hvat)
            refine intervalIntegrable_iff.2 (Integrable.bdd_mul (c := w 0) hi ?_ ?_)
            · exact (intervalIntegrable_iff.1 hw'int).aestronglyMeasurable
            · exact (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall hbound)
          have hsplit : ∫ r in a..t, g r * v r
              = (∫ r in a..t, w' (t - r) * v r) - w' (t - a) * ∫ r in a..t, v r := by
            rw [← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_sub hprod (hvat.const_mul _)]
            refine integral_congr (fun r _ => ?_)
            simp only [hg]; ring
          have heqw : ∫ r in a..t, w' (t - r) * v r = ∫ r in a..t, w (t - r) * v r := by
            refine integral_congr (fun r hr => ?_)
            rw [uIcc_of_le htm.1] at hr
            simp only [hw']
            rw [max_eq_left (by linarith [hr.2])]
          have hwa : w' (t - a) = w (t - a) := by
            simp only [hw']; rw [max_eq_left (by linarith [htm.1])]
          rw [hsplit, heqw, hwa] at hk'
          have hwp : 0 ≤ w (t - a) := hwnn _ (by linarith [htm.1])
          have hNt : w (t - a) * N t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwp hneg.le
          simp only [hN] at hNt
          nlinarith
        -- k touches N from below, so their derivatives agree
        have hmin' : IsLocalMin (fun s => N s - k s) t := by
          refine eventually_of_mem hnhds (fun s hs => ?_)
          have h1 : k s ≤ P s := hkle s hs s ⟨hs.1, le_rfl⟩
          have h2 : P s ≤ N s := min_le_left _ _
          have h3 : N t - k t = 0 := by rw [heq, hPN]; ring
          show N t - k t ≤ N s - k s
          linarith
        have := hmin'.hasDerivAt_eq_zero (hNd.sub hkd.hasDerivAt)
        linarith
      · -- the running minimum is at its largest possible value 0
        have hkt : k t = 0 := by rw [heq]; exact min_eq_right hpos
        have hmax : IsLocalMax k t := by
          refine eventually_of_mem hnhds (fun s hs => ?_)
          show k s ≤ k t
          rw [hkt]; exact hk0 s hs
        rw [hmax.deriv_eq_zero]
  intro t ht
  have hkt : AbsolutelyContinuousOnInterval k a t :=
    hkac.mono (by rw [hIcc, uIcc_of_le ht.1]; exact hsubIcc t ht)
  have hFTC := hkt.integral_deriv_eq_sub
  have hnn : 0 ≤ ∫ x in a..t, deriv k x := by
    rw [integral_of_le ht.1]
    refine setIntegral_nonneg_of_ae_restrict ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hder, hb', hkac.ae_differentiableAt] with x hx hxb hxd hxm
    have hxI : x ∈ Ioo a b := ⟨hxm.1, lt_of_le_of_ne (hxm.2.trans ht.2) hxb⟩
    exact hx hxI (hxd (hIcc ▸ Ioo_subset_Icc_self hxI))
  have h1 : 0 ≤ k t := by rw [hFTC, hka] at hnn; linarith
  have h2 : k t ≤ P t := hkle t ht t ⟨ht.1, le_rfl⟩
  have h3 : P t ≤ N t := min_le_left _ _
  exact le_trans h1 (le_trans h2 h3)

/-- The alive-or-excluded condition is imposed only for times in `C` outside the exceptional set `B`. -/
theorem price_on_set {w y : ℝ → ℝ} {t0 t1 k0 c' : ℝ} {B C : Set ℝ} (h01 : t0 ≤ t1)
    (hw : AntitoneOn w (Ici 0)) (hwnn : ∀ s, 0 ≤ s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hy : IntegrableOn y (Iic t1)) (hypos : ∀ t, 0 ≤ y t) (hk0 : 0 ≤ k0)
    (hstrict : k0 * (∫ s in Ioi (0:ℝ), w s) < c')
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hCsub : C ⊆ Ioc t0 t1)
    (h : ∀ᵐ t, t ∈ C → t ∉ B → k0 ≤ y t ∨ c' ≤ ∫ r in Iic t, w (t - r) * y r) :
    k0 * volume.real (C \ B) ≤ ∫ r in Iic t1, y r := by
  set w' : ℝ → ℝ := fun s => w (max s 0) with hw'
  have hw'a : Antitone w' := fun p q hpq =>
    hw (mem_Ici.2 (le_max_right p 0)) (mem_Ici.2 (le_max_right q 0)) (max_le_max hpq le_rfl)
  have hw'nn : ∀ s, 0 ≤ w' s := fun s => hwnn _ (le_max_right _ _)
  have hw'le : ∀ s, w' s ≤ w 0 := fun s =>
    hw self_mem_Ici (mem_Ici.2 (le_max_right s 0)) (le_max_right s 0)
  have hkm : ∀ t : ℝ, Measurable (fun r => w' (t - r)) := fun t =>
    hw'a.measurable.comp (measurable_const.sub measurable_id)
  have hkint : ∀ (t : ℝ) (f : ℝ → ℝ) (S : Set ℝ), IntegrableOn f S →
      IntegrableOn (fun r => w' (t - r) * f r) S := by
    intro t f S hf
    refine Integrable.bdd_mul (c := w 0) hf (hkm t).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun r => by
      rw [Real.norm_of_nonneg (hw'nn _)]; exact hw'le _)
  have hvol : volume C ≠ ⊤ := measure_ne_top_of_subset hCsub measure_Ioc_lt_top.ne
  -- raise `y` to `k0` on the exceptional set
  set e : ℝ → ℝ := (C ∩ B).indicator (fun t => max (k0 - y t) 0) with he
  set y' : ℝ → ℝ := fun t => y t + e t with hy'
  have henn : ∀ t, 0 ≤ e t := fun t =>
    indicator_nonneg (fun _ _ => le_max_right _ _) t
  have hele : ∀ t, e t ≤ (C ∩ B).indicator (fun _ => k0) t := by
    intro t
    refine indicator_le_indicator (max_le ?_ hk0)
    linarith [hypos t]
  have hy'ge : ∀ t, y t ≤ y' t := fun t => le_add_of_nonneg_right (henn t)
  have hy'pos : ∀ t, 0 ≤ y' t := fun t => (hypos t).trans (hy'ge t)
  have hCB : MeasurableSet (C ∩ B) := hC.inter hB
  have hCBfin : volume (C ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hvol
  have hbig : Integrable ((C ∩ B).indicator (fun _ : ℝ => k0)) :=
    (integrable_indicator_iff hCB).2 (integrableOn_const hCBfin)
  have heint : IntegrableOn e (Iic t1) := by
    have h1 : IntegrableOn (fun t => max (k0 - y t) 0) ((C ∩ B) ∩ Iic t1) := by
      have hs : volume ((C ∩ B) ∩ Iic t1) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hCBfin
      exact ((integrableOn_const (C := k0) hs).sub (hy.mono_set inter_subset_right)).pos_part
    show Integrable e (volume.restrict (Iic t1))
    rw [he, integrable_indicator_iff hCB, IntegrableOn, Measure.restrict_restrict hCB]
    exact h1
  have hy'int : IntegrableOn y' (Iic t1) := Integrable.add hy heint
  have hup : ∫ r in Iic t1, y' r ≤ (∫ r in Iic t1, y r) + k0 * volume.real (C ∩ B) := by
    have h1 : ∫ r in Iic t1, y' r = (∫ r in Iic t1, y r) + ∫ r in Iic t1, e r :=
      integral_add hy heint
    have h2 : ∫ r in Iic t1, e r ≤ ∫ r in Iic t1, (C ∩ B).indicator (fun _ => k0) r :=
      integral_mono heint hbig.integrableOn hele
    have h3 : ∫ r in Iic t1, (C ∩ B).indicator (fun _ => k0) r = k0 * volume.real (C ∩ B) := by
      have hsub : Iic t1 ∩ (C ∩ B) = C ∩ B :=
        inter_eq_right.2 (fun x hx => (hCsub hx.1).2)
      rw [setIntegral_indicator hCB, hsub, setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  -- apply the monotone-kernel inequality
  set z : ℝ → ℝ := C.indicator (fun _ => k0) with hz
  set v : ℝ → ℝ := fun t => y' t - z t with hv
  have hzint : Integrable z := (integrable_indicator_iff hC).2 (integrableOn_const hvol)
  set M0 := ∫ r in Iic t0, y' r with hM0
  have hM0nn : 0 ≤ M0 := integral_nonneg (fun r => hy'pos r)
  have hsubI : Ioc t0 t1 ⊆ Iic t1 := Ioc_subset_Iic_self
  have hyI : ∀ t, t ∈ Icc t0 t1 → IntervalIntegrable y' volume t0 t := fun t ht =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (hy'int.mono_set (fun x hx => hx.2.trans ht.2))
  have hvI : ∀ t, t ∈ Icc t0 t1 → IntervalIntegrable v volume t0 t := fun t ht =>
    (hyI t ht).sub hzint.intervalIntegrable
  have key := monotone_kernel (w := w) (v := v) (a := t0) (b := t1) (M0 := M0) h01 hw hwnn
    (hvI t1 ⟨h01, le_rfl⟩) hM0nn (by
      filter_upwards [h] with t ht htI
      by_cases htC : t ∈ C
      swap
      · left; simp only [hv, hz, indicator_of_notMem htC, sub_zero]; exact hy'pos t
      have hzt : z t = k0 := by simp [hz, htC]
      have hcase : k0 ≤ y' t ∨ c' ≤ ∫ r in Iic t, w (t - r) * y r := by
        by_cases htB : t ∈ B
        · left
          have : e t = max (k0 - y t) 0 := indicator_of_mem (show t ∈ C ∩ B from ⟨htC, htB⟩) _
          simp only [hy', this]
          linarith [le_max_left (k0 - y t) 0]
        · exact (ht htC htB).imp_left (fun h' => h'.trans (hy'ge t))
      rcases hcase with h1 | h1
      · left; simp only [hv, hzt]; linarith
      right
      have htt : t0 ≤ t := htI.1.le
      have htm : t ∈ Icc t0 t1 := ⟨htt, htI.2⟩
      have hIic : Iic t ⊆ Iic t1 := Iic_subset_Iic.2 htI.2
      have hyt : IntegrableOn y (Iic t) := hy.mono_set hIic
      have hy't : IntegrableOn y' (Iic t) := hy'int.mono_set hIic
      -- pass from `y` to `y'` and split at `t0`
      have h2 : c' ≤ ∫ r in Iic t, w' (t - r) * y' r := by
        have heq : ∫ r in Iic t, w (t - r) * y r = ∫ r in Iic t, w' (t - r) * y r := by
          refine setIntegral_congr_fun measurableSet_Iic (fun r hr => ?_)
          simp only [hw']; rw [max_eq_left (sub_nonneg.2 hr)]
        rw [heq] at h1
        exact h1.trans (integral_mono (hkint t y _ hyt) (hkint t y' _ hy't)
          (fun r => mul_le_mul_of_nonneg_left (hy'ge r) (hw'nn _)))
      have h3 : ∫ r in Iic t, w' (t - r) * y' r
          = (∫ r in Iic t0, w' (t - r) * y' r) + ∫ r in t0..t, w' (t - r) * y' r := by
        have := integral_Iic_sub_Iic (hkint t y' _ (hy't.mono_set (Iic_subset_Iic.2 htt)))
          (hkint t y' _ hy't)
        linarith
      have h4 : ∫ r in Iic t0, w' (t - r) * y' r ≤ w' (t - t0) * M0 := by
        have hy0 : IntegrableOn y' (Iic t0) := hy't.mono_set (Iic_subset_Iic.2 htt)
        rw [hM0, ← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on (hkint t y' _ hy0) (hy0.const_mul _) measurableSet_Iic
          (fun r hr => mul_le_mul_of_nonneg_right (hw'a ?_) (hy'pos r))
        exact sub_le_sub_left hr t
      have h5 : ∫ r in t0..t, w' (t - r) * z r ≤ k0 * ∫ s in Ioi (0:ℝ), w s := by
        have hmono : Monotone (fun r => w' (t - r)) := fun p q hpq => hw'a (by linarith)
        have h51 : ∫ r in t0..t, w' (t - r) * z r ≤ ∫ r in t0..t, k0 * w' (t - r) := by
          refine intervalIntegral.integral_mono_on htt ?_
            ((hmono.intervalIntegrable).const_mul k0) (fun r _ => ?_)
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le htt).2
              (hkint t z _ hzint.integrableOn)
          rw [mul_comm k0]
          refine mul_le_mul_of_nonneg_left ?_ (hw'nn _)
          exact indicator_le_self' (fun _ _ => hk0) r
        have h52 : ∫ r in t0..t, w' (t - r) = ∫ s in (0:ℝ)..(t - t0), w s := by
          rw [intervalIntegral.integral_comp_sub_left (fun s => w' s) t, sub_self]
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le (by linarith)] at hs
          simp only [hw']; rw [max_eq_left hs.1]
        have h53 : ∫ s in (0:ℝ)..(t - t0), w s ≤ ∫ s in Ioi (0:ℝ), w s := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine setIntegral_mono_set hwi ?_ (Eventually.of_forall (fun x hx => hx.1))
          exact (ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall (fun x hx => hwnn x (le_of_lt hx)))
        rw [intervalIntegral.integral_const_mul, h52] at h51
        exact h51.trans (mul_le_mul_of_nonneg_left h53 hk0)
      have h6 : ∫ r in t0..t, w (t - r) * v r
          = (∫ r in t0..t, w' (t - r) * y' r) - ∫ r in t0..t, w' (t - r) * z r := by
        have i1 : IntervalIntegrable (fun r => w' (t - r) * y' r) volume t0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le htt).2
            (hkint t y' _ (hy't.mono_set Ioc_subset_Iic_self))
        have i2 : IntervalIntegrable (fun r => w' (t - r) * z r) volume t0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le htt).2 (hkint t z _ hzint.integrableOn)
        rw [← intervalIntegral.integral_sub i1 i2]
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [uIcc_of_le htt] at hr
        simp only [hv, hw']
        rw [max_eq_left (by linarith [hr.2])]; ring
      have h7 : w' (t - t0) = w (t - t0) := by
        simp only [hw']; rw [max_eq_left (by linarith)]
      rw [h6, ← h7]
      linarith)
  have hfin := key t1 ⟨h01, le_rfl⟩
  have hzfin : ∫ r in t0..t1, z r = k0 * volume.real C := by
    rw [intervalIntegral.integral_of_le h01, hz, setIntegral_indicator hC,
      inter_eq_right.2 hCsub, setIntegral_const, smul_eq_mul, mul_comm]
  have hvfin : ∫ r in t0..t1, v r = (∫ r in t0..t1, y' r) - ∫ r in t0..t1, z r :=
    intervalIntegral.integral_sub (hyI t1 ⟨h01, le_rfl⟩) hzint.intervalIntegrable
  have htot : (∫ r in Iic t1, y' r) = M0 + ∫ r in t0..t1, y' r := by
    have := integral_Iic_sub_Iic (hy'int.mono_set (Iic_subset_Iic.2 h01)) hy'int
    linarith
  have hsplit : volume.real (C ∩ B) + volume.real (C \ B) = volume.real C :=
    measureReal_inter_add_sdiff hB hvol
  rw [hvfin, hzfin] at hfin
  have : k0 * volume.real C ≤ (∫ r in Iic t1, y r) + k0 * volume.real (C ∩ B) := by linarith
  rw [← hsplit, mul_add] at this
  linarith

/-- With an exceptional set `B`, the price is paid on a length `l - |B|`. -/
theorem price_bound {w y : ℝ → ℝ} {t0 l k0 c' : ℝ} {B : Set ℝ} (hl : 0 ≤ l)
    (hw : AntitoneOn w (Ici 0)) (hwnn : ∀ s, 0 ≤ s → 0 ≤ w s) (hwi : IntegrableOn w (Ioi 0))
    (hy : IntegrableOn y (Iic (t0 + l))) (hypos : ∀ t, 0 ≤ y t) (hk0 : 0 ≤ k0)
    (hstrict : k0 * (∫ s in Ioi (0:ℝ), w s) < c') (hB : MeasurableSet B)
    (h : ∀ᵐ t, t ∈ Ioc t0 (t0 + l) → t ∉ B → k0 ≤ y t ∨ c' ≤ ∫ r in Iic t, w (t - r) * y r) :
    k0 * (l - volume.real (B ∩ Ioc t0 (t0 + l))) ≤ ∫ r in Iic (t0 + l), y r := by
  refine le_trans (le_of_eq ?_) (price_on_set (B := B) (C := Ioc t0 (t0 + l))
    (by linarith) hw hwnn hwi hy hypos hk0 hstrict hB measurableSet_Ioc Subset.rfl h)
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := Ioc t0 (t0 + l)) hB
    measure_Ioc_lt_top.ne
  rw [inter_comm, Real.volume_real_Ioc_of_le (by linarith)] at h1
  congr 1
  linarith

/-- **Level step** of the corollary: it uses only the one-dose bound `one`. -/
theorem level_of_one {k J : ℝ → ℝ} {l δ c ρ se : ℝ}
    (hl : 0 < l) (hδ1 : δ < 1) (hc : 0 < c) (hρ : 0 < ρ)
    (hk : ContinuousOn k (Ico 0 se)) (hk0 : k 0 = 0) (hknn : ∀ s ∈ Ico 0 se, 0 ≤ k s)
    (hJ : ContinuousOn J (Ico 0 se))
    (hJm : ∀ x ∈ Ico 0 se, ∀ z ∈ Ico 0 se, x < z → 0 < J z → J x < J z)
    (one : ∀ s ∈ Ioo 0 se, k s * J s < c * ρ → (1 - δ) * l * k s ≤ ρ) :
    ∀ s ∈ Ioo 0 se, J s ≤ (1 - δ) * c * l → (1 - δ) * l * k s ≤ ρ := by
  intro s hs hJs
  have hsI : s ∈ Ico 0 se := ⟨hs.1.le, hs.2⟩
  have h1δ : 0 < (1 - δ) * l := mul_pos (by linarith) hl
  rcases lt_or_ge (k s * J s) (c * ρ) with hlt | hge
  · exact one s hs hlt
  have hsub : Icc 0 s ⊆ Ico 0 se := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩
  have hf : ContinuousOn (fun r => k r * J r) (Icc 0 s) := (hk.mono hsub).mul (hJ.mono hsub)
  have hcρ : 0 < c * ρ := mul_pos hc hρ
  set h : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 2) with hh
  have hh0 : ∀ n, 0 < h n := fun n => by simp only [hh]; positivity
  have hh1 : ∀ n, h n < 1 := fun n => by
    simp only [hh]
    rw [div_lt_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hex : ∀ n, ∃ r ∈ Icc 0 s, k r * J r = (1 - h n) * (c * ρ) := by
    intro n
    refine intermediate_value_Icc hs.1.le hf ⟨?_, ?_⟩
    · show k 0 * J 0 ≤ _
      rw [hk0, zero_mul]
      exact mul_nonneg (by linarith [hh1 n]) hcρ.le
    · exact le_trans (mul_le_of_le_one_left hcρ.le (by linarith [hh0 n])) hge
  choose r hr hrf using hex
  have hr1 : ∀ n, (1 - δ) * l * k (r n) ≤ ρ ∧ (1 - h n) * J s ≤ J (r n) := by
    intro n
    have hpos : 0 < k (r n) * J (r n) := by
      rw [hrf]; exact mul_pos (by linarith [hh1 n]) hcρ
    have hr0 : 0 < r n := by
      rcases (hr n).1.lt_or_eq with h' | h'
      · exact h'
      rw [← h', hk0, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
    have hkr : 0 ≤ k (r n) := hknn _ (hsub (hr n))
    have h2 := one (r n) ⟨hr0, lt_of_le_of_lt (hr n).2 hs.2⟩ (by
      rw [hrf]; nlinarith [hh0 n])
    refine ⟨h2, ?_⟩
    have hkr' : 0 < k (r n) := by
      rcases hkr.lt_or_eq with h' | h'
      · exact h'
      rw [← h', zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
    have h3 : (1 - h n) * ((1 - δ) * c * l) ≤ J (r n) := by
      have h4 : k (r n) * ((1 - h n) * ((1 - δ) * c * l)) ≤ k (r n) * J (r n) := by
        rw [hrf]
        have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith [hh1 n] : (0:ℝ) ≤ 1 - h n) hc.le)
        nlinarith
      exact le_of_mul_le_mul_left h4 hkr'
    exact le_trans (mul_le_mul_of_nonneg_left hJs (by linarith [hh1 n])) h3
  obtain ⟨x, hx, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hr
  have hwithin : Tendsto (r ∘ φ) atTop (𝓝[Ico 0 se] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall (fun n => hsub (hr _))⟩
  have hJlim : Tendsto (fun n => J (r (φ n))) atTop (𝓝 (J x)) := (hJ x (hsub hx)).tendsto.comp hwithin
  have hklim : Tendsto (fun n => k (r (φ n))) atTop (𝓝 (k x)) := (hk x (hsub hx)).tendsto.comp hwithin
  have hhlim : Tendsto (fun n => h (φ n)) atTop (𝓝 0) := by
    have h0 : Tendsto h atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr (fun n => ?_)
      simp only [hh, Function.comp, Nat.cast_add, Nat.cast_one]; ring
    exact h0.comp hφ.tendsto_atTop
  have hJx : J s ≤ J x := by
    have : Tendsto (fun n => (1 - h (φ n)) * J s) atTop (𝓝 ((1 - 0) * J s)) :=
      (tendsto_const_nhds.sub hhlim).mul_const _
    rw [sub_zero, one_mul] at this
    exact le_of_tendsto_of_tendsto' this hJlim (fun n => (hr1 (φ n)).2)
  have hks : 0 ≤ k s := hknn s hsI
  have hJpos : 0 < J s := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hks hcon
    linarith
  have hxs : x = s := by
    refine le_antisymm hx.2 (not_lt.1 (fun hlt => ?_))
    exact absurd (hJm x (hsub hx) s hsI hlt hJpos) (not_lt.2 hJx)
  rw [hxs] at hklim
  exact le_of_tendsto' (hklim.const_mul ((1 - δ) * l)) (fun n => (hr1 (φ n)).1)

/-- `J s` is the integral of the kernel of dose `s`. Each `s < se` may have its own exceptional set, of
measure at most `δ * l`. -/
theorem price_corollary {y D k J : ℝ → ℝ} {l δ c ρ se : ℝ}
    (hl : 0 < l) (hδ1 : δ < 1) (hc : 0 < c) (hρ : 0 < ρ)
    (hD : Monotone D) (hDnn : ∀ r, 0 ≤ D r)
    (hDi : ∀ s ∈ Ioo 0 se, IntegrableOn (fun τ => D (s * Real.exp (-τ))) (Ioi 0))
    (hDJ : ∀ s ∈ Ioo 0 se, ∫ τ in Ioi (0:ℝ), D (s * Real.exp (-τ)) = J s)
    (hk : ContinuousOn k (Ico 0 se)) (hk0 : k 0 = 0) (hknn : ∀ s ∈ Ico 0 se, 0 ≤ k s)
    (hJ : ContinuousOn J (Ico 0 se))
    (hJm : ∀ x ∈ Ico 0 se, ∀ z ∈ Ico 0 se, x < z → 0 < J z → J x < J z)
    (hy : Integrable y) (hypos : ∀ t, 0 ≤ y t) (hres : ∫ t, y t ≤ ρ)
    (halive : ∀ s ∈ Ioo 0 se, ∃ B : Set ℝ, MeasurableSet B ∧
      volume.real (B ∩ Ioc (Real.log s) (Real.log s + l)) ≤ δ * l ∧
      ∀ᵐ t, t ∈ Ioc (Real.log s) (Real.log s + l) → t ∉ B →
        k s ≤ y t ∨ c * ρ ≤ ∫ r in Iic t, D (s * Real.exp (-(t - r))) * y r) :
    ∀ s ∈ Ioo 0 se, J s ≤ (1 - δ) * c * l → (1 - δ) * l * k s ≤ ρ := by
  -- the bound for one dose
  have one : ∀ s ∈ Ioo 0 se, k s * J s < c * ρ → (1 - δ) * l * k s ≤ ρ := by
    intro s hs hlt
    obtain ⟨B, hB, hBm, h⟩ := halive s hs
    have hks : 0 ≤ k s := hknn s ⟨hs.1.le, hs.2⟩
    have hwa : AntitoneOn (fun τ => D (s * Real.exp (-τ))) (Ici 0) := by
      intro p _ q _ hpq
      exact hD (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hs.1.le)
    have h1 := price_bound (w := fun τ => D (s * Real.exp (-τ))) (y := y) (t0 := Real.log s)
      (l := l) (k0 := k s) (c' := c * ρ) (B := B) hl.le hwa (fun _ _ => hDnn _) (hDi s hs)
      hy.integrableOn hypos hks (by rw [hDJ s hs]; exact hlt) hB h
    have h2 : ∫ r in Iic (Real.log s + l), y r ≤ ∫ r, y r :=
      setIntegral_le_integral hy (Eventually.of_forall hypos)
    have h3 : k s * (l - δ * l) ≤ k s * (l - volume.real (B ∩ Ioc (Real.log s) (Real.log s + l))) :=
      mul_le_mul_of_nonneg_left (by linarith) hks
    nlinarith
  exact level_of_one hl hδ1 hc hρ hk hk0 hknn hJ hJm one

/-- The tangent line from `(0,1)` lies below `min 1 (z^(-1/b))`. -/
theorem tangent_below {z b : ℝ} (hz : 0 < z) (hb : 0 < b) :
    1 - (1/b) * (1 + 1/b) ^ (-(1 + b)) * z ≤ min 1 (z ^ (-(1/b))) := by
  set q := 1 + 1/b with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqb : 0 < q ^ b := Real.rpow_pos_of_pos hq0 b
  set u := z / q ^ b with hu
  have hu0 : 0 < u := div_pos hz hqb
  have hzu : z = q ^ b * u := by rw [hu]; field_simp
  have hL : (1/b) * q ^ (-(1 + b)) * z = (1/b) * u / q := by
    have : q ^ (-(1 + b)) = (q ^ b)⁻¹ * q⁻¹ := by
      rw [Real.rpow_neg hq0.le, Real.rpow_add hq0, Real.rpow_one, mul_inv, mul_comm]
    rw [this, hzu]; field_simp
  have hR : z ^ (-(1/b)) = u ^ (-(1/b)) / q := by
    rw [hzu, Real.mul_rpow hqb.le hu0.le, ← Real.rpow_mul hq0.le,
      show b * -(1/b) = -1 by field_simp, Real.rpow_neg_one]
    ring
  rw [hL, hR]
  refine le_min ?_ ?_
  · have : 0 ≤ (1/b) * u / q := by positivity
    linarith
  have h1 : 1 + 1/b - (1/b) * u ≤ u ^ (-(1/b)) := by
    rw [Real.rpow_def_of_pos hu0]
    have h2 := Real.add_one_le_exp (Real.log u * -(1/b))
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu0)
      (by positivity : (0:ℝ) ≤ 1/b)
    nlinarith
  rw [le_div_iff₀ hq0]
  have h4 : (1 - 1/b * u / q) * q = q - 1/b * u := by field_simp
  rw [h4, hq]; exact h1

/-- Contact point of the tangent. -/
theorem tangent_contact {b : ℝ} (hb : 0 < b) :
    1 - (1/b) * (1 + 1/b) ^ (-(1 + b)) * (1 + 1/b) ^ b
      = min 1 (((1 + 1/b) ^ b) ^ (-(1/b))) := by
  set q := 1 + 1/b with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : 1 ≤ q := by rw [hq]; have : 0 ≤ 1/b := by positivity
                         linarith
  have h1 : (q ^ b) ^ (-(1/b)) = q⁻¹ := by
    rw [← Real.rpow_mul hq0.le, show b * -(1/b) = -1 by field_simp, Real.rpow_neg_one]
  have h2 : q ^ (-(1 + b)) * q ^ b = q⁻¹ := by
    rw [← Real.rpow_add hq0, show -(1 + b) + b = -1 by ring, Real.rpow_neg_one]
  rw [h1, min_eq_right (inv_le_one_of_one_le₀ hq1), mul_assoc, h2]
  have h3 : q * b = b + 1 := by rw [hq]; field_simp
  have h4 : b + 1 ≠ 0 := by positivity
  field_simp
  linarith

end MonotoneKernel
