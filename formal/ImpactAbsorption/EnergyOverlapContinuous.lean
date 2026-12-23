import ImpactAbsorption.EnergyOverlapGeneral

/-!
# The lower bound for laws that are merely continuous

No existence or uniqueness of motions is assumed; the motions used are built with a scalar Peano theorem proved
here.
-/

namespace ImpactGeneral

open Real Set Filter Topology

/-- Scalar Peano theorem on `[0,1]` for a bounded continuous field. -/
theorem peano {f : ℝ → ℝ → ℝ} {B : ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hB : ∀ t y, |f t y| ≤ B) (y0 : ℝ) :
    ∃ y : ℝ → ℝ, y 0 = y0 ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (f t (y t)) (Icc 0 1) t := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  set W := Icc (-(2*B)) (2*B) with hW
  have Wc : IsCompact W := isCompact_Icc
  have W0 : (0:ℝ) ∈ W := ⟨by linarith, by linarith⟩
  set gn : ℕ → ℝ → ℝ → ℝ := fun n t y =>
    sInf ((fun s => f t (y + s) + ((n:ℝ)+1) * |s|) '' W) with hgn
  have cS : ∀ (n : ℕ) (t y : ℝ), Continuous fun s => f t (y + s) + ((n:ℝ)+1) * |s| := by
    intro n t y
    exact (hf.comp (continuous_const.prodMk (continuous_const.add continuous_id))).add
      (continuous_const.mul continuous_abs)
  have att : ∀ (n : ℕ) t y, ∃ s ∈ W, gn n t y = f t (y + s) + ((n:ℝ)+1) * |s| ∧
      ∀ s' ∈ W, f t (y + s) + ((n:ℝ)+1) * |s| ≤ f t (y + s') + ((n:ℝ)+1) * |s'| := by
    intro n t y
    obtain ⟨s, hs, e, h⟩ := Wc.exists_sInf_image_eq_and_le ⟨0, W0⟩ (cS n t y).continuousOn
    exact ⟨s, hs, e, h⟩
  have le_at : ∀ (n : ℕ) t y, gn n t y ≤ f t y := by
    intro n t y
    obtain ⟨s, _, e, h⟩ := att n t y
    rw [e]
    simpa using h 0 W0
  have le_all : ∀ (n : ℕ) t y z, gn n t y ≤ f t z + ((n:ℝ)+1) * |z - y| := by
    intro n t y z
    by_cases hz : z - y ∈ W
    · obtain ⟨s, _, e, h⟩ := att n t y
      rw [e]
      have := h _ hz
      rwa [add_sub_cancel] at this
    · have big : 2 * B < |z - y| := by
        by_contra hc
        push Not at hc
        exact hz (abs_le.mp hc)
      have h1 := (abs_le.mp (hB t z)).1
      have h2 := (abs_le.mp (hB t y)).2
      have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : |z - y| ≤ ((n:ℝ)+1) * |z - y| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
      exact (le_at n t y).trans (by linarith)
  have glip : ∀ (n : ℕ) t, LipschitzWith ((n:ℝ)+1).toNNReal (gn n t) := by
    intro n t
    refine LipschitzWith.of_le_add_mul' _ (fun y y' => ?_)
    obtain ⟨s, _, e, _⟩ := att n t y'
    have := le_all n t y (y' + s)
    have tri : |y' + s - y| ≤ |s| + |y - y'| := by
      have : y' + s - y = s + (y' - y) := by ring
      rw [this, abs_sub_comm y y']; exact abs_add_le _ _
    have n0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
    have := mul_le_mul_of_nonneg_left tri n0
    rw [e, Real.dist_eq]
    linarith
  have gbd : ∀ (n : ℕ) t y, |gn n t y| ≤ B := by
    intro n t y
    obtain ⟨s, _, e, _⟩ := att n t y
    refine abs_le.mpr ⟨?_, (le_at n t y).trans (abs_le.mp (hB t y)).2⟩
    rw [e]
    have := (abs_le.mp (hB t (y+s))).1
    have : 0 ≤ ((n:ℝ)+1) * |s| := mul_nonneg (by positivity) (abs_nonneg _)
    linarith
  have gcont : ∀ n : ℕ, Continuous fun p : ℝ × ℝ => gn n p.1 p.2 := by
    intro n
    refine Wc.continuous_sInf (f := fun (p : ℝ × ℝ) s => f p.1 (p.2 + s) + ((n:ℝ)+1) * |s|) ?_
    exact (hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd))).add
      (continuous_const.mul (continuous_abs.comp continuous_snd))
  clear hgn
  clear_value gn
  -- approximate solutions
  have sol : ∀ n : ℕ, ∃ y : ℝ → ℝ, y 0 = y0 ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (gn n t (y t)) (Icc 0 1) t := by
    intro n
    have hpl : IsPicardLindelof (gn n) (tmin := 0) (tmax := 1)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ y0 B.toNNReal 0 B.toNNReal ((n:ℝ)+1).toNNReal := by
      refine ⟨fun t _ => (glip n t).lipschitzOnWith, fun y _ => ?_, fun t _ y _ => ?_, ?_⟩
      · exact ((gcont n).comp (continuous_id.prodMk continuous_const)).continuousOn
      · rw [Real.coe_toNNReal _ B0, Real.norm_eq_abs]; exact gbd n t y
      · simp
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose y hy0 hy using sol
  have ylip : ∀ n : ℕ, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |y n s - y n t| ≤ B * |s - t| := by
    intro n s hs t ht
    have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B)
      (fun x hx => hy n x hx) (fun x _ => by rw [Real.norm_eq_abs]; exact gbd n _ _) ht hs
    simpa [Real.norm_eq_abs] using this
  have ybd : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, y n t ∈ Icc (y0 - B) (y0 + B) := by
    intro n t ht
    have h := ylip n t ht 0 (left_mem_Icc.mpr zero_le_one)
    rw [hy0, sub_zero, abs_of_nonneg ht.1] at h
    have := h.trans (mul_le_of_le_one_right B0 ht.2)
    have := abs_le.mp this
    exact ⟨by linarith, by linarith⟩
  -- a limit along a free ultrafilter
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have Uat : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have lim : ∀ t : Icc (0:ℝ) 1, ∃ z, Tendsto (fun n => y n t) U (𝓝 z) := by
    intro t
    obtain ⟨z, _, hz⟩ := (isCompact_Icc (a := y0 - B) (b := y0 + B)).ultrafilter_le_nhds
      (U.map (fun n => y n t)) (by
        rw [le_principal_iff]
        exact Filter.mem_map.mpr (Filter.univ_mem' (fun n => ybd n t t.2)))
    exact ⟨z, hz⟩
  choose z hz using lim
  set Y : ℝ → ℝ := fun t => z (projIcc 0 1 zero_le_one t) with hY
  have Yt : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun n => y n t) U (𝓝 (Y t)) := by
    intro t ht
    simp only [hY, projIcc_of_mem zero_le_one ht]
    exact hz ⟨t, ht⟩
  have Ylip : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |Y s - Y t| ≤ B * |s - t| := by
    intro s hs t ht
    exact le_of_tendsto ((Yt s hs).sub (Yt t ht)).abs (Eventually.of_forall fun n => ylip n s hs t ht)
  have Yc : ContinuousOn Y (Icc 0 1) := by
    refine LipschitzOnWith.continuousOn (K := B.toNNReal) (LipschitzOnWith.of_dist_le_mul ?_)
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ B0]
    exact Ylip s hs t ht
  have unif : ∀ d > 0, ∀ᶠ n in (U : Filter ℕ), ∀ t ∈ Icc (0:ℝ) 1, |y n t - Y t| ≤ d := by
    intro d d0
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * B + 1) * 2 / d)
    have N0 : (0:ℝ) < N := lt_trans (div_pos (by linarith) d0) hN
    have net : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (N+1),
        |y n (k/N) - Y (k/N)| ≤ d / 2 := by
      rw [eventually_all_finset]
      intro k hk
      have kI : (k:ℝ)/N ∈ Icc (0:ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_one N0]
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have := Metric.tendsto_nhds.mp (Yt _ kI) (d/2) (by linarith)
      exact this.mono fun n h => le_of_lt (by rwa [Real.dist_eq] at h)
    refine net.mono (fun n hn t ht => ?_)
    set k := ⌊t * N⌋₊ with hk
    have kN : (k:ℝ) ≤ t * N := Nat.floor_le (mul_nonneg ht.1 N0.le)
    have kN' : t * N < k + 1 := Nat.lt_floor_add_one _
    have kle : k ≤ N := by
      have : (k:ℝ) ≤ N := kN.trans (mul_le_of_le_one_left N0.le ht.2)
      exact_mod_cast this
    have kI : (k:ℝ)/N ∈ Icc (0:ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one N0]; exact_mod_cast kle
    have close : |t - k/N| ≤ 1/N := by
      have e : t - k/N = (t * N - k)/N := by field_simp
      rw [e, abs_div, abs_of_pos N0, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) N0.le
    have small : B * (1/N) ≤ d/4 := by
      rw [div_lt_iff₀ d0] at hN
      rw [mul_one_div, div_le_iff₀ N0]; nlinarith
    have a := (ylip n t ht _ kI).trans (mul_le_mul_of_nonneg_left close B0)
    have b := (Ylip _ kI t ht).trans (mul_le_mul_of_nonneg_left (show |(k:ℝ)/N - t| ≤ 1/N by rw [abs_sub_comm]; exact close) B0)
    have c := hn k (Finset.mem_range.mpr (Nat.lt_succ_of_le kle))
    have tri1 := abs_sub_le (y n t) (y n (k/N)) (Y t)
    have tri2 := abs_sub_le (y n (k/N)) (Y (k/N)) (Y t)
    linarith
  -- the field converges uniformly
  have gunif : ∀ d > 0, ∀ᶠ n in (U : Filter ℕ), ∀ t ∈ Icc (0:ℝ) 1,
      |gn n t (y n t) - f t (Y t)| ≤ d := by
    intro d d0
    have uc := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (y0 - 3*B) (y0 + 3*B))).uniformContinuousOn_of_continuous
      hf.continuousOn
    obtain ⟨dl, dl0, hdl⟩ := Metric.uniformContinuousOn_iff.mp uc (d/2) (by linarith)
    have big : ∀ᶠ n : ℕ in (U : Filter ℕ), (2*B+1)/dl < (n:ℝ) :=
      Uat (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _))
    filter_upwards [big, unif (min (dl/2) 1) (lt_min (by linarith) one_pos)] with n hn hu t ht
    · have Yb : Y t ∈ Icc (y0 - B) (y0 + B) := by
        have := isClosed_Icc.mem_of_tendsto (Yt t ht) (Eventually.of_forall fun n : ℕ => ybd n t ht)
        exact this
      have yb := ybd n t ht
      have close : |y n t - Y t| < dl := lt_of_le_of_lt ((hu t ht).trans (min_le_left _ _)) (by linarith)
      have mem : ∀ w, |w - y n t| ≤ 2*B → (t, w) ∈ Icc (0:ℝ) 1 ×ˢ Icc (y0 - 3*B) (y0 + 3*B) := by
        intro w hw
        have := abs_le.mp hw
        exact ⟨ht, by linarith [yb.1], by linarith [yb.2]⟩
      have memY : (t, Y t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (y0 - 3*B) (y0 + 3*B) :=
        ⟨ht, by linarith [Yb.1], by linarith [Yb.2]⟩
      have memy : (t, y n t) ∈ Icc (0:ℝ) 1 ×ˢ Icc (y0 - 3*B) (y0 + 3*B) :=
        mem _ (by rw [sub_self, abs_zero]; linarith)
      have pd : ∀ a b : ℝ, |a - b| < dl → dist ((t, a) : ℝ × ℝ) (t, b) < dl := by
        intro a b h
        rw [Prod.dist_eq]; simp only [dist_self]
        rw [Real.dist_eq]; exact max_lt dl0 h
      have c1 : |f t (y n t) - f t (Y t)| < d/2 := by
        have := hdl _ memy _ memY (pd _ _ close)
        rwa [Real.dist_eq] at this
      have c2 : f t (y n t) - d/2 ≤ gn n t (y n t) := by
        obtain ⟨s, hs, e, _⟩ := att n t (y n t)
        rw [e]
        have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        rcases lt_or_ge |s| dl with h | h
        · have := hdl _ (mem (y n t + s) (by rw [add_sub_cancel_left]; exact abs_le.mpr hs)) _ memy
            (pd _ _ (by rwa [add_sub_cancel_left]))
          rw [Real.dist_eq] at this
          have := (abs_lt.mp this).1
          have : 0 ≤ ((n:ℝ)+1) * |s| := mul_nonneg (by positivity) (abs_nonneg _)
          linarith
        · have h1 := (abs_le.mp (hB t (y n t + s))).1
          have h2 := (abs_le.mp (hB t (y n t))).2
          rw [div_lt_iff₀ dl0] at hn
          have : (n:ℝ) * dl ≤ ((n:ℝ)+1) * |s| :=
            mul_le_mul (by linarith) h dl0.le (by positivity)
          linarith
      have c3 := le_at n t (y n t)
      have := abs_lt.mp c1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  set F : ℝ → ℝ := fun s => f s (Y ((projIcc (0:ℝ) 1 zero_le_one s : Icc (0:ℝ) 1) : ℝ)) with hF
  have Fc : Continuous F := by
    have : Continuous fun s => Y ((projIcc (0:ℝ) 1 zero_le_one s : Icc (0:ℝ) 1) : ℝ) :=
      Yc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc (0:ℝ) 1 zero_le_one s).2)
    exact hf.comp (continuous_id.prodMk this)
  have FY : ∀ s ∈ Icc (0:ℝ) 1, F s = f s (Y s) := by
    intro s hs; simp only [hF, projIcc_of_mem zero_le_one hs]
  have integ : ∀ t ∈ Icc (0:ℝ) 1, Y t = y0 + ∫ s in (0:ℝ)..t, F s := by
    intro t ht
    have sub : uIcc 0 t ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) ht
    have gi : ∀ n, IntervalIntegrable (fun s => gn n s (y n s)) MeasureTheory.volume 0 t := by
      intro n
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ sub)
      exact (gcont n).comp_continuousOn (continuousOn_id.prodMk
        (fun s hs => (hy n s hs).continuousWithinAt))
    have eqn : ∀ n, y n t = y0 + ∫ s in (0:ℝ)..t, gn n s (y n s) := by
      intro n
      have : ∫ s in (0:ℝ)..t, gn n s (y n s) = y n t - y n 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
          (fun s hs => ((hy n s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono
            (Icc_subset_Icc_right ht.2)) (fun s hs => ?_) (gi n)
        have sI : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2.trans_le ht.2⟩
        exact ((hy n s (Ico_subset_Icc_self sI)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem sI)).mono Ioi_subset_Ici_self
      rw [this, hy0]; ring
    have conv : Tendsto (fun n => ∫ s in (0:ℝ)..t, gn n s (y n s)) U
        (𝓝 (∫ s in (0:ℝ)..t, F s)) := by
      refine Metric.tendsto_nhds.mpr (fun d d0 => ?_)
      refine (gunif (d/2) (by linarith)).mono (fun n hn => ?_)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (gi n) (Fc.intervalIntegrable _ _)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := d/2)
        (f := fun s => gn n s (y n s) - F s) (fun s hs => by
          have sI : s ∈ Icc (0:ℝ) 1 := sub (uIoc_subset_uIcc hs)
          rw [Real.norm_eq_abs, FY s sI]; exact hn s sI)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at this
      have := this.trans (mul_le_of_le_one_right (by linarith : (0:ℝ) ≤ d/2) ht.2)
      linarith
    have lhs : Tendsto (fun n => y0 + ∫ s in (0:ℝ)..t, gn n s (y n s)) U (𝓝 (Y t)) :=
      (Yt t ht).congr eqn
    exact tendsto_nhds_unique lhs (tendsto_const_nhds.add conv)
  refine ⟨Y, ?_, fun t ht => ?_⟩
  · have := integ 0 (left_mem_Icc.mpr zero_le_one)
    rwa [intervalIntegral.integral_same, add_zero] at this
  · have d := ((Fc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y0).hasDerivWithinAt
      (s := Icc 0 1)
    rw [← FY t ht]
    exact d.congr (fun s hs => integ s hs) (integ t ht)

/-- Continuous, nonnegative laws. -/
structure Continuous0 (Phi : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => Phi p.1 p.2) (Icc 0 1 ×ˢ Ioi 0)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, ∀ u > 0, 0 ≤ Phi x u

variable {M A0 : Set ℝ} {R eps rho a : ℝ} {Phi : ℝ → ℝ → ℝ} {A : ℝ → Set ℝ}

/-- Lower bound for continuous laws. -/
theorem lower_bound_continuous (hM : Masses M R) (a0 : 0 < a)
    (hA : ∀ m ∈ M, Icc a (R * a / m) ⊆ A m) (e0 : 0 < eps) (e1 : eps < 1)
    (hPhi : Continuous0 Phi) (hr : HasRatioA M A eps Phi rho) : I M R eps ≤ rho := by
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have R0 : 0 < R := by linarith
  have m0 : ∀ m ∈ M, 0 < m := fun m hm => lt_of_lt_of_le one_pos (hM.one_le m hm)
  have aA : a ∈ A R := hA R hM.max_mem ⟨le_rfl, by rw [mul_div_cancel_left₀ _ R0.ne']⟩
  have ea : 0 < eps * a := mul_pos e0 a0
  have eaa : eps * a < a := mul_lt_of_lt_one_left a0 e1
  have aRa : a ≤ R * a := le_mul_of_one_le_left a0.le R1
  set lo := eps * a / 2 with hlo
  have lo0 : 0 < lo := by positivity
  set N := R * log (1 / eps) with hN
  have N0 : 0 < N := mul_pos R0 (log_pos (by rw [lt_div_iff₀ e0]; linarith))
  -- a globally continuous bounded version of `Phi` on speeds in `[lo, R a]`
  set cl : ℝ → ℝ := fun x => max 0 (min x 1) with hcl
  have clI : ∀ x, cl x ∈ Icc (0:ℝ) 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have clid : ∀ x ∈ Icc (0:ℝ) 1, cl x = x := fun x hx => by
    simp only [hcl]; rw [min_eq_left hx.2, max_eq_right hx.1]
  have clc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  set k0 : ℝ → ℝ := fun u => max lo (min u (R * a)) with hk0
  have loRa : lo ≤ R * a := by
    have : lo ≤ a := by rw [hlo]; linarith
    linarith
  have k0I : ∀ u, k0 u ∈ Icc lo (R * a) := fun u => ⟨le_max_left _ _, max_le loRa (min_le_right _ _)⟩
  have k0id : ∀ u ∈ Icc lo (R * a), k0 u = u := fun u hu => by
    simp only [hk0]; rw [min_eq_left hu.2, max_eq_right hu.1]
  have k0c : Continuous k0 := continuous_const.max (continuous_id.min continuous_const)
  set P : ℝ → ℝ → ℝ := fun x u => Phi (cl x) (k0 u) with hP
  have Pc : Continuous fun p : ℝ × ℝ => P p.1 p.2 :=
    hPhi.cont.comp_continuous (f := fun p : ℝ × ℝ => (cl p.1, k0 p.2))
      ((clc.comp continuous_fst).prodMk (k0c.comp continuous_snd))
      (fun p => ⟨clI _, lt_of_lt_of_le lo0 (k0I _).1⟩)
  have P0 : ∀ x u, 0 ≤ P x u := fun x u =>
    hPhi.nonneg _ (clI x) _ (lt_of_lt_of_le lo0 (k0I u).1)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc lo (R * a))).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => Phi p.1 p.2)
    (hPhi.cont.mono (fun p hp => ⟨hp.1, lt_of_lt_of_le lo0 hp.2.1⟩))
  have PB : ∀ x u, P x u ≤ B := fun x u =>
    (le_abs_self _).trans (by simpa using hB (cl x, k0 u) ⟨clI x, k0I u⟩)
  have Peq : ∀ x ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc lo (R * a), P x u = Phi x u := by
    intro x hx u hu
    simp only [hP]; rw [clid x hx, k0id u hu]
  -- the heavy slow body
  obtain ⟨U, U0, Ud⟩ := peano (f := fun x u => -(P x u / R)) (B := B / R)
    ((Pc.div_const R).neg) (fun x u => by
      rw [abs_neg, abs_of_nonneg (div_nonneg (P0 x u) R0.le)]
      exact div_le_div_of_nonneg_right (PB x u) R0.le) a
  have Uc : ContinuousOn U (Icc 0 1) := fun x hx => (Ud x hx).continuousWithinAt
  have Uanti : AntitoneOn U (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) Uc
      (f' := fun x => -(P x (U x) / R))
      (fun x hx => (Ud x (interior_subset hx)).mono interior_subset) (fun x _ => ?_)
    exact neg_nonpos.mpr (div_nonneg (P0 _ _) R0.le)
  have Ua : ∀ x ∈ Icc (0:ℝ) 1, U x ≤ a := fun x hx =>
    U0 ▸ Uanti (left_mem_Icc.mpr zero_le_one) hx hx.1
  have Umot : ∀ X ∈ Icc (0:ℝ) 1, eps * a ≤ U X → Motion Phi R a X U := by
    intro X hX h
    have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hX.2
    have low : ∀ s ∈ Icc 0 X, eps * a ≤ U s := fun s hs => h.trans (Uanti (sub hs) hX hs.2)
    refine ⟨U0, fun s hs => lt_of_lt_of_le ea (low s hs), fun s hs => ?_⟩
    have mem : U s ∈ Icc lo (R * a) :=
      ⟨le_trans (by rw [hlo]; linarith) (low s hs), (Ua s (sub hs)).trans aRa⟩
    have := (Ud s (sub hs)).mono sub
    rwa [Peq s (sub hs) _ mem] at this
  have U1 : U 1 ≤ eps * a := by
    by_contra hn
    push Not at hn
    have := hr.stop R hM.max_mem a aA U (Umot 1 (right_mem_Icc.mpr zero_le_one) hn.le)
    linarith
  obtain ⟨xs, hxs, Uxs⟩ := intermediate_value_Icc' zero_le_one Uc
    (show eps * a ∈ Icc (U 1) (U 0) by rw [U0]; exact ⟨U1, eaa.le⟩)
  have sub : Icc 0 xs ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hxs.2
  have Ulow : ∀ x ∈ Icc 0 xs, eps * a ≤ U x := fun x hx => Uxs ▸ Uanti (sub hx) hxs hx.2
  have Upos : ∀ x ∈ Icc 0 xs, 0 < U x := fun x hx => lt_of_lt_of_le ea (Ulow x hx)
  have Umem : ∀ x ∈ Icc 0 xs, U x ∈ Icc lo (R * a) := fun x hx =>
    ⟨le_trans (by rw [hlo]; linarith) (Ulow x hx), (Ua x (sub hx)).trans aRa⟩
  have Ude : ∀ x ∈ Icc 0 xs, HasDerivWithinAt U (-(Phi x (U x) / R)) (Icc 0 xs) x := by
    intro x hx
    have := (Ud x (sub hx)).mono sub
    rwa [Peq x (sub hx) _ (Umem x hx)] at this
  have rho0 : 0 ≤ rho := by
    have z : (0:ℝ) ∈ Icc 0 xs := left_mem_Icc.mpr hxs.1
    have lim := hr.limit R hM.max_mem a aA 0 (left_mem_Icc.mpr zero_le_one) U
      (Umot 0 (left_mem_Icc.mpr zero_le_one) (by rw [U0]; exact eaa.le))
    rw [U0] at lim
    have := (hPhi.nonneg 0 (left_mem_Icc.mpr zero_le_one) a a0).trans lim
    rw [mul_assoc] at this
    exact nonneg_of_mul_nonneg_left this (mul_pos R0 a0)
  -- G and the roof D
  have Gm : Monotone (G M) := by
    intro s t st
    obtain ⟨n, hn, e⟩ := exists_min hM t
    rw [e]
    exact (G_le hM hn s).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right st (m0 n hn).le)) (m0 n hn).le)
  set D : ℝ → ℝ := fun T => R * a / G M (min (max T 0) N) with hD
  have tc : Continuous fun T : ℝ => min (max T 0) N :=
    (continuous_id.max continuous_const).min continuous_const
  have Dc : Continuous D :=
    continuous_const.div ((G_cont hM).comp tc) (fun T => (G_pos hM _).ne')
  have Ga : ∀ T, 1 ≤ G M (min (max T 0) N) := fun T => one_le_G hM (le_min (le_max_right _ _) N0.le)
  have Dle : ∀ T, D T ≤ R * a := fun T => div_le_self (mul_nonneg R0.le a0.le) (Ga T)
  have Dge : ∀ T, eps * a ≤ D T := by
    intro T
    have h1 : G M (min (max T 0) N) ≤ R / eps := by
      refine (Gm (min_le_right _ _)).trans ((G_le hM hM.max_mem N).trans_eq ?_)
      have : N / R = log (1 / eps) := by rw [hN]; field_simp
      rw [this, exp_log (by positivity)]; ring
    rw [hD]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (mul_nonneg R0.le a0.le) (G_pos hM _) h1)
    field_simp
  -- the clock
  set c1 : ℝ → ℝ := fun x => max 0 (min x xs) with hc1
  have c1I : ∀ x, c1 x ∈ Icc 0 xs := fun x => ⟨le_max_left _ _, max_le hxs.1 (min_le_right _ _)⟩
  have c1id : ∀ x ∈ Icc 0 xs, c1 x = x := fun x hx => by
    simp only [hc1]; rw [min_eq_left hx.2, max_eq_right hx.1]
  have c1c : Continuous c1 := continuous_const.max (continuous_id.min continuous_const)
  have Uc1 : Continuous fun x => U (c1 x) :=
    Uc.comp_continuous c1c (fun x => sub (c1I x))
  set hb : ℝ → ℝ → ℝ := fun x u => P x u / k0 u with hhb
  have hbc : Continuous fun p : ℝ × ℝ => hb p.1 p.2 :=
    Pc.div (k0c.comp continuous_snd) (fun p => (lt_of_lt_of_le lo0 (k0I _).1).ne')
  have hb0 : ∀ x u, 0 ≤ hb x u := fun x u => div_nonneg (P0 _ _) (lo0.le.trans (k0I u).1)
  have hbB : ∀ x u, hb x u ≤ B / lo := fun x u =>
    div_le_div₀ ((P0 x u).trans (PB x u)) (PB x u) lo0 (k0I u).1
  set seg : ℝ → ℝ → ℝ → ℝ := fun x T s =>
    U (c1 x) + s * (max (U (c1 x)) (D T) - U (c1 x)) with hseg
  set g : ℝ → ℝ → ℝ := fun x T => sSup ((fun s => hb (c1 x) (seg x T s)) '' Icc (0:ℝ) 1) with hg
  have segc : Continuous fun q : (ℝ × ℝ) × ℝ => seg q.1.1 q.1.2 q.2 := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => U (c1 q.1.1) :=
      Uc1.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun q : (ℝ × ℝ) × ℝ => D q.1.2 :=
      Dc.comp (continuous_snd.comp continuous_fst)
    exact h1.add (continuous_snd.mul ((h1.max h2).sub h1))
  have argc : Continuous fun q : (ℝ × ℝ) × ℝ => (c1 q.1.1, seg q.1.1 q.1.2 q.2) :=
    (c1c.comp (continuous_fst.comp continuous_fst)).prodMk segc
  have gc : Continuous fun p : ℝ × ℝ => g p.1 p.2 :=
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).continuous_sSup
      (f := fun (p : ℝ × ℝ) s => hb (c1 p.1) (seg p.1 p.2 s))
      (Continuous.comp (g := fun z : ℝ × ℝ => hb z.1 z.2)
        (f := fun q : (ℝ × ℝ) × ℝ => (c1 q.1.1, seg q.1.1 q.1.2 q.2)) hbc argc)
  have bdd : ∀ x T, BddAbove ((fun s => hb (c1 x) (seg x T s)) '' Icc (0:ℝ) 1) :=
    fun x T => ⟨B / lo, by rintro _ ⟨s, _, rfl⟩; exact hbB _ _⟩
  have g_ge : ∀ x T, ∀ u ∈ Icc (U (c1 x)) (max (U (c1 x)) (D T)), hb (c1 x) u ≤ g x T := by
    intro x T u hu
    refine le_csSup (bdd x T) ?_
    rcases (le_max_left (U (c1 x)) (D T)).lt_or_eq with h | h
    · refine ⟨(u - U (c1 x)) / (max (U (c1 x)) (D T) - U (c1 x)), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith [hu.1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [hu.2]
      · have : max (U (c1 x)) (D T) - U (c1 x) ≠ 0 := (sub_pos.mpr h).ne'
        simp only [hseg]
        rw [div_mul_cancel₀ _ this]; ring_nf
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      have : u = U (c1 x) := le_antisymm (h ▸ hu.2) hu.1
      simp only [hseg, zero_mul, add_zero, this]
  have g_le : ∀ x T c, (∀ u ∈ Icc (U (c1 x)) (max (U (c1 x)) (D T)), hb (c1 x) u ≤ c) → g x T ≤ c := by
    intro x T c h
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have d : 0 ≤ max (U (c1 x)) (D T) - U (c1 x) := sub_nonneg.mpr (le_max_left _ _)
    refine h _ ⟨le_add_of_nonneg_right (mul_nonneg hs.1 d), ?_⟩
    have := mul_le_of_le_one_left d hs.2
    simp only [hseg]; linarith
  have g0 : ∀ x T, 0 ≤ g x T := fun x T =>
    (hb0 _ _).trans (g_ge x T _ ⟨le_rfl, le_max_left _ _⟩)
  have gB : ∀ x T, g x T ≤ B / lo := fun x T => g_le x T _ (fun _ _ => hbB _ _)
  obtain ⟨T, T0, Td⟩ := peano (f := g) (B := B / lo) gc
    (fun x t => by rw [abs_of_nonneg (g0 x t)]; exact gB x t) 0
  have Tde : ∀ x ∈ Icc 0 xs, HasDerivWithinAt T (g x (T x)) (Icc 0 xs) x := fun x hx =>
    (Td x (sub hx)).mono sub
  have Tc : ContinuousOn T (Icc 0 xs) := fun x hx => (Tde x hx).continuousWithinAt
  have mono_on : ∀ (f f' : ℝ → ℝ) (p q : ℝ), Icc p q ⊆ Icc 0 xs →
      (∀ x ∈ Icc p q, HasDerivWithinAt f (f' x) (Icc p q) x) → (∀ x ∈ Icc p q, 0 ≤ f' x) →
      MonotoneOn f (Icc p q) := by
    intro f f' p q _ hd hn
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
      (fun x hx => hn x (interior_subset hx))
  have Tmono : MonotoneOn T (Icc 0 xs) :=
    mono_on T _ 0 xs le_rfl Tde (fun x _ => g0 _ _)
  have zI : (0:ℝ) ∈ Icc 0 xs := left_mem_Icc.mpr hxs.1
  have Tnn : ∀ x ∈ Icc 0 xs, 0 ≤ T x := fun x hx => T0 ▸ Tmono zI hx hx.1
  have hbeq : ∀ x ∈ Icc 0 xs, ∀ u ∈ Icc (eps * a) (R * a), hb x u = Phi x u / u := by
    intro x hx u hu
    have mem : u ∈ Icc lo (R * a) := ⟨le_trans (by rw [hlo]; linarith) hu.1, hu.2⟩
    simp only [hhb]; rw [Peq x (sub hx) u mem, k0id u mem]
  -- (1)  R log U + T is nondecreasing
  have one : MonotoneOn (fun x => R * log (U x) + T x) (Icc 0 xs) := by
    refine mono_on _ (fun x => R * (-(Phi x (U x) / R) / U x) + g x (T x)) 0 xs le_rfl
      (fun x hx => (((Ude x hx).log (Upos x hx).ne').const_mul R).add (Tde x hx)) (fun x hx => ?_)
    have h1 := g_ge x (T x) (U x) (by rw [c1id x hx]; exact ⟨le_rfl, le_max_left _ _⟩)
    rw [c1id x hx, hbeq x hx _ ⟨Ulow x hx, (Ua x (sub hx)).trans aRa⟩] at h1
    have e : R * (-(Phi x (U x) / R) / U x) = -(Phi x (U x) / U x) := by
      have := (Upos x hx).ne'
      field_simp
    rw [e]; linarith
  -- the end point
  have ex : ∃ x1 ∈ Icc 0 xs, T x1 = N := by
    have hN' : N ≤ T xs := by
      have h1 := one zI (right_mem_Icc.mpr hxs.1) hxs.1
      simp only [U0, T0, add_zero, Uxs] at h1
      rw [log_mul e0.ne' a0.ne'] at h1
      have : N = -(R * log eps) := by rw [hN, one_div, log_inv]; ring
      linarith
    obtain ⟨x1, hx1, e⟩ := intermediate_value_Icc hxs.1 Tc
      (show N ∈ Icc (T 0) (T xs) by rw [T0]; exact ⟨N0.le, hN'⟩)
    exact ⟨x1, hx1, e⟩
  obtain ⟨x1, hx1, Tx1⟩ := ex
  have sub1 : Icc 0 x1 ⊆ Icc 0 xs := Icc_subset_Icc_right hx1.2
  have TN : ∀ x ∈ Icc 0 x1, T x ≤ N := fun x hx => Tx1 ▸ Tmono (sub1 hx) hx1 hx.2
  have Deq : ∀ x ∈ Icc 0 x1, D (T x) = R * a / G M (T x) := by
    intro x hx
    simp only [hD]; rw [max_eq_left (Tnn x (sub1 hx)), min_eq_left (TN x hx)]
  -- (2)  D(T) / U is nonincreasing
  have two : ∀ x ∈ Icc 0 x1, ∀ y ∈ Icc 0 x, U x ≤ D (T x) → U y ≤ D (T y) := by
    intro x hx y hy h
    have yI : y ∈ Icc 0 x1 := ⟨hy.1, hy.2.trans hx.2⟩
    have Gx := G_pos hM (T x)
    have Gy := G_pos hM (T y)
    have TT : T y ≤ T x := Tmono (sub1 yI) (sub1 hx) hy.2
    have GG : G M (T y) * exp ((T x - T y) / R) ≤ G M (T x) := by
      obtain ⟨n, hn, e⟩ := exists_min hM (T x)
      have n0 := m0 n hn
      have q : (T x - T y) / R ≤ (T x - T y) / n :=
        div_le_div_of_nonneg_left (by linarith) n0 (hM.le_max n hn)
      refine (mul_le_mul (G_le hM hn (T y)) (exp_le_exp.mpr q) (exp_pos _).le
        (mul_nonneg n0.le (exp_pos _).le)).trans_eq ?_
      rw [e, mul_assoc, ← exp_add]; congr 2; ring
    have h1 := one (sub1 yI) (sub1 hx) hy.2
    simp only at h1
    have h2 := log_le_log (mul_pos Gy (exp_pos _)) GG
    rw [log_mul Gy.ne' (exp_pos _).ne', log_exp] at h2
    have h3 : log (U y) - log (U x) ≤ (T x - T y) / R := by
      rw [le_div_iff₀ R0]; linarith
    have h4 := log_le_log (Upos x (sub1 hx)) h
    rw [Deq x hx, log_div (mul_pos R0 a0).ne' Gx.ne'] at h4
    rw [Deq y yI]
    refine (log_le_log_iff (Upos y (sub1 yI)) (div_pos (mul_pos R0 a0) Gy)).mp ?_
    rw [log_div (mul_pos R0 a0).ne' Gy.ne']
    linarith
  -- (3)  the clock never runs faster than rho G
  have three : ∀ x ∈ Icc 0 x1, g x (T x) ≤ rho * G M (T x) := by
    intro x hx
    have xs' := sub1 hx
    have xI := sub xs'
    refine g_le _ _ _ (fun u hu => ?_)
    rw [c1id x xs'] at hu ⊢
    have Gx := G_pos hM (T x)
    rcases lt_or_ge (D (T x)) (U x) with h | h
    · have ue : u = U x := le_antisymm (by rw [max_eq_left h.le] at hu; exact hu.2) hu.1
      rw [ue, hbeq x xs' _ ⟨Ulow x xs', (Ua x xI).trans aRa⟩, div_le_iff₀ (Upos x xs')]
      have lim := hr.limit R hM.max_mem a aA x xI U (Umot x xI (Ulow x xs'))
      refine lim.trans ?_
      rw [Deq x hx, div_lt_iff₀ Gx] at h
      have := mul_le_mul_of_nonneg_left h.le rho0
      nlinarith
    · rw [max_eq_right h] at hu
      obtain ⟨mu, hmu, emu⟩ := exists_min hM (T x)
      have mu0 := m0 mu hmu
      have subx : Icc 0 x ⊆ Icc 0 x1 := Icc_subset_Icc_right hx.2
      have below : ∀ y ∈ Icc 0 x, U y ≤ D (T y) := fun y hy => two x hx y hy h
      have uD : u ≤ R * a := hu.2.trans (Dle _)
      have u0 : 0 < u := lt_of_lt_of_le (Upos x xs') hu.1
      set cx : ℝ → ℝ := fun y => max 0 (min y x) with hcx
      have cxI : ∀ y, cx y ∈ Icc 0 x := fun y => ⟨le_max_left _ _, max_le hx.1 (min_le_right _ _)⟩
      have cxid : ∀ y ∈ Icc 0 x, cx y = y := fun y hy => by
        simp only [hcx]; rw [min_eq_left hy.2, max_eq_right hy.1]
      have cxc : Continuous cx := continuous_const.max (continuous_id.min continuous_const)
      have cxxs : ∀ y, cx y ∈ Icc 0 xs := fun y => sub1 (subx (cxI y))
      have Ucx : Continuous fun y => U (cx y) := Uc.comp_continuous cxc (fun y => sub (cxxs y))
      have Tcx : Continuous fun y => T (cx y) := Tc.comp_continuous cxc cxxs
      set K : ℝ → ℝ → ℝ := fun y w => max (U (cx y)) (min w (D (T (cx y)))) with hK
      have KI : ∀ y w, K y w ∈ Icc (eps * a) (R * a) := fun y w =>
        ⟨(Ulow _ (cxxs y)).trans (le_max_left _ _),
          max_le ((Ua _ (sub (cxxs y))).trans aRa) ((min_le_right _ _).trans (Dle _))⟩
      have KIlo : ∀ y w, K y w ∈ Icc lo (R * a) := fun y w =>
        ⟨le_trans (by rw [hlo]; linarith) (KI y w).1, (KI y w).2⟩
      -- backward motion of mass mu, written in s = x - y
      set fv : ℝ → ℝ → ℝ := fun s w => P (cx (x - s)) (K (x - s) w) / mu with hfv
      have fvc : Continuous fun p : ℝ × ℝ => fv p.1 p.2 := by
        have h1 : Continuous fun p : ℝ × ℝ => x - p.1 := continuous_const.sub continuous_fst
        have h2 : Continuous fun p : ℝ × ℝ => K (x - p.1) p.2 :=
          (Ucx.comp h1).max (continuous_snd.min (Dc.comp (Tcx.comp h1)))
        exact (Continuous.comp (g := fun z : ℝ × ℝ => P z.1 z.2)
          (f := fun p : ℝ × ℝ => (cx (x - p.1), K (x - p.1) p.2)) Pc
          ((cxc.comp h1).prodMk h2)).div_const mu
      obtain ⟨v, v0, vd⟩ := peano (f := fv) (B := B / mu) fvc (fun s w => by
        rw [abs_of_nonneg (div_nonneg (P0 _ _) mu0.le)]
        exact div_le_div_of_nonneg_right (PB _ _) mu0.le) u
      set w : ℝ → ℝ := fun y => v (x - y) with hw
      have flip : MapsTo (fun y => x - y) (Icc 0 x) (Icc 0 1) := fun y hy =>
        ⟨by linarith [hy.2], by linarith [hy.1, xI.2]⟩
      have wx : w x = u := by simp [hw, v0]
      have wd : ∀ y ∈ Icc 0 x, HasDerivWithinAt w (-(Phi y (K y (w y)) / mu)) (Icc 0 x) y := by
        intro y hy
        have d := (vd (x - y) (flip hy)).comp y
          (((hasDerivAt_id y).const_sub x).hasDerivWithinAt (s := Icc 0 x)) flip
        have e : x - (x - y) = y := by ring
        simp only [Function.comp_def, id, hfv, e] at d
        refine d.congr_deriv ?_
        rw [cxid y hy, Peq y (sub (sub1 (subx hy))) _ (KIlo _ _)]
        simp only [hw]; ring
      have wc : ContinuousOn w (Icc 0 x) := fun y hy => (wd y hy).continuousWithinAt
      -- w stays above U
      have above : ∀ y ∈ Icc 0 x, U y ≤ w y := by
        intro y hy
        by_contra hn
        push Not at hn
        have subyx : Icc y x ⊆ Icc 0 x := Icc_subset_Icc_left hy.1
        set S := Icc y x ∩ (fun z => w z - U z) ⁻¹' Ici 0 with hS
        have dc : ContinuousOn (fun z => w z - U z) (Icc y x) :=
          (wc.mono subyx).sub (Uc.mono ((subyx.trans (subx.trans sub1)).trans sub))
        have Sc : IsCompact S :=
          isCompact_Icc.of_isClosed_subset
            (dc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
        have xS : x ∈ S := ⟨right_mem_Icc.mpr hy.2, by
          show 0 ≤ w x - U x
          rw [wx]; linarith [hu.1]⟩
        obtain ⟨y', hy', ymin⟩ := Sc.exists_isLeast ⟨x, xS⟩
        have sub' : Icc y y' ⊆ Icc 0 x := fun z hz => ⟨hy.1.trans hz.1, hz.2.trans hy'.1.2⟩
        have anti : AntitoneOn (fun z => w z - U z) (Icc y y') := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            ((wc.mono sub').sub (Uc.mono ((sub'.trans (subx.trans sub1)).trans sub)))
            (f' := fun z => -(Phi z (K z (w z)) / mu) - -(Phi z (U z) / R))
            (fun z hz => ?_) (fun z hz => ?_)
          · have zz := sub' (interior_subset hz)
            exact ((wd z zz).mono (interior_subset.trans sub')).sub
              ((Ude z (sub1 (subx zz))).mono (interior_subset.trans (sub'.trans (subx.trans sub1))))
          · rw [interior_Icc] at hz
            have zz := sub' (Ioo_subset_Icc_self hz)
            have zxs := sub1 (subx zz)
            have lt : w z < U z := by
              by_contra hc
              push Not at hc
              have : z ∈ S := ⟨⟨hz.1.le, hz.2.le.trans hy'.1.2⟩, sub_nonneg.mpr hc⟩
              exact absurd (ymin this) (not_le.mpr hz.2)
            have Ke : K z (w z) = U z := by
              simp only [hK]; rw [cxid z zz]
              exact max_eq_left ((min_le_left _ _).trans lt.le)
            rw [Ke]
            have p0 := hPhi.nonneg z (sub zxs) _ (Upos z zxs)
            have := div_le_div_of_nonneg_left p0 mu0 (hM.le_max mu hmu)
            linarith
        have := anti (left_mem_Icc.mpr hy'.1.1) (right_mem_Icc.mpr hy'.1.1) hy'.1.1
        have q : 0 ≤ w y' - U y' := hy'.2
        linarith
      have wpos : ∀ y ∈ Icc 0 x, 0 < w y := fun y hy =>
        lt_of_lt_of_le (Upos y (sub1 (subx hy))) (above y hy)
      have Kmin : ∀ y ∈ Icc 0 x, K y (w y) = min (w y) (D (T y)) := by
        intro y hy
        simp only [hK]; rw [cxid y hy]
        exact max_eq_right (le_min (above y hy) (below y hy))
      -- log w + T/mu is nondecreasing
      have mw : MonotoneOn (fun y => log (w y) + T y / mu) (Icc 0 x) := by
        refine mono_on _ (fun y => -(Phi y (K y (w y)) / mu) / w y + g y (T y) / mu) 0 x
          (subx.trans sub1) (fun y hy => ((wd y hy).log (wpos y hy).ne').add
            (((Tde y (sub1 (subx hy))).mono (subx.trans sub1)).div_const mu)) (fun y hy => ?_)
        have yxs := sub1 (subx hy)
        have Kle : K y (w y) ≤ w y := by rw [Kmin y hy]; exact min_le_left _ _
        have Kge : U y ≤ K y (w y) := by
          rw [Kmin y hy]; exact le_min (above y hy) (below y hy)
        have KD : K y (w y) ≤ D (T y) := by rw [Kmin y hy]; exact min_le_right _ _
        have K0 : 0 < K y (w y) := lt_of_lt_of_le (Upos y yxs) Kge
        have h1 := g_ge y (T y) (K y (w y))
          (by rw [c1id y yxs]; exact ⟨Kge, KD.trans (le_max_right _ _)⟩)
        rw [c1id y yxs, hbeq y yxs _ (KI _ _)] at h1
        have h2 : Phi y (K y (w y)) / w y ≤ g y (T y) :=
          (div_le_div_of_nonneg_left (hPhi.nonneg y (sub yxs) _ K0) K0 Kle).trans h1
        have e : -(Phi y (K y (w y)) / mu) / w y + g y (T y) / mu
            = (g y (T y) - Phi y (K y (w y)) / w y) / mu := by ring
        rw [e]; exact div_nonneg (by linarith) mu0.le
      -- log G(T) - T/mu is nondecreasing up to x
      have mG : ∀ y ∈ Icc 0 x, ∀ z ∈ Icc 0 x, y ≤ z →
          G M (T y) * exp ((T z - T y) / mu) ≤ G M (T z) := by
        intro y hy z hz yz
        have TT : T y ≤ T z := Tmono (sub1 (subx hy)) (sub1 (subx hz)) yz
        have Tzx : T z ≤ T x := Tmono (sub1 (subx hz)) xs' hz.2
        have key : ∃ n ∈ M, G M (T z) = n * exp (T z / n) ∧ (T y < T z → n ≤ mu) := by
          rcases Tzx.lt_or_eq with lt | eq
          · obtain ⟨n, hn, e⟩ := exists_min hM (T z)
            refine ⟨n, hn, e, fun _ => ?_⟩
            have n0 := m0 n hn
            by_contra hc
            push Not at hc
            have a1 : n * exp (T z / n) ≤ mu * exp (T z / mu) := e ▸ G_le hM hmu (T z)
            have a2 : mu * exp (T x / mu) ≤ n * exp (T x / n) := emu ▸ G_le hM hn (T x)
            have l1 := log_le_log (mul_pos n0 (exp_pos _)) a1
            have l2 := log_le_log (mul_pos mu0 (exp_pos _)) a2
            rw [log_mul n0.ne' (exp_pos _).ne', log_mul mu0.ne' (exp_pos _).ne', log_exp, log_exp]
              at l1 l2
            have inv : n⁻¹ < mu⁻¹ := (inv_lt_inv₀ n0 mu0).mpr hc
            have : (T x - T z) * (mu⁻¹ - n⁻¹) ≤ 0 := by
              simp only [div_eq_mul_inv] at l1 l2; nlinarith
            exact absurd this (not_le.mpr (mul_pos (by linarith) (by linarith)))
          · exact ⟨mu, hmu, by rw [eq]; exact emu, fun _ => le_rfl⟩
        obtain ⟨n, hn, e, mon⟩ := key
        have n0 := m0 n hn
        rcases TT.lt_or_eq with lt | eq
        · have q : (T z - T y) / mu ≤ (T z - T y) / n :=
            div_le_div_of_nonneg_left (by linarith) n0 (mon lt)
          refine (mul_le_mul (G_le hM hn (T y)) (exp_le_exp.mpr q) (exp_pos _).le
            (mul_nonneg n0.le (exp_pos _).le)).trans_eq ?_
          rw [e, mul_assoc, ← exp_add]; congr 2; ring
        · rw [eq, sub_self, zero_div, exp_zero, mul_one]
      have under : ∀ y ∈ Icc 0 x, w y ≤ D (T y) := by
        intro y hy
        have yI := subx hy
        have Gy := G_pos hM (T y)
        have Gx' := G_pos hM (T x)
        have xx : x ∈ Icc 0 x := right_mem_Icc.mpr hx.1
        have h1 := mw hy xx hy.2
        have h2 := log_le_log (mul_pos Gy (exp_pos _)) (mG y hy x xx hy.2)
        rw [log_mul Gy.ne' (exp_pos _).ne', log_exp, sub_div] at h2
        have h3 := log_le_log u0 hu.2
        rw [Deq x hx, log_div (mul_pos R0 a0).ne' Gx'.ne'] at h3
        simp only [wx] at h1
        rw [Deq y yI]
        refine (log_le_log_iff (wpos y hy) (div_pos (mul_pos R0 a0) Gy)).mp ?_
        rw [log_div (mul_pos R0 a0).ne' Gy.ne']
        linarith
      -- so w is a genuine motion of mass mu from an allowed arrival
      have Kw : ∀ y ∈ Icc 0 x, K y (w y) = w y := fun y hy => by
        rw [Kmin y hy]; exact min_eq_left (under y hy)
      have zx : (0:ℝ) ∈ Icc 0 x := left_mem_Icc.mpr hx.1
      have mot : Motion Phi mu (w 0) x w := by
        refine ⟨rfl, wpos, fun y hy => ?_⟩
        have := wd y hy
        rwa [Kw y hy] at this
      have w0up : w 0 ≤ u * exp (T x / mu) := by
        have h := mw zx (right_mem_Icc.mpr hx.1) hx.1
        simp only [wx, T0, zero_div, add_zero] at h
        refine (log_le_log_iff (wpos 0 zx) (mul_pos u0 (exp_pos _))).mp ?_
        rw [log_mul u0.ne' (exp_pos _).ne', log_exp]; exact h
      have arr : w 0 ∈ A mu := by
        refine hA mu hmu ⟨?_, ?_⟩
        · have := above 0 zx; rwa [U0] at this
        · refine w0up.trans ?_
          have Gx' := G_pos hM (T x)
          have h := hu.2
          rw [Deq x hx, le_div_iff₀ Gx', emu] at h
          rw [le_div_iff₀ mu0]
          nlinarith
      have lim := hr.limit mu hmu (w 0) arr x xI w mot
      rw [wx] at lim
      rw [hbeq x xs' u ⟨(Ulow x xs').trans hu.1, uD⟩, div_le_iff₀ u0]
      refine lim.trans ?_
      rw [emu]
      have := mul_le_mul_of_nonneg_left w0up (mul_nonneg rho0 mu0.le)
      nlinarith
  -- (4)  accounting
  have acc : AntitoneOn (fun x => Θ M (T x) - rho * x) (Icc 0 x1) := by
    have d : ∀ x ∈ Icc 0 x1, HasDerivWithinAt (fun x => Θ M (T x) - rho * x)
        ((G M (T x))⁻¹ * g x (T x) - rho * 1) (Icc 0 x1) x := fun x hx =>
      ((Θ_deriv hM (T x)).comp_hasDerivWithinAt x ((Tde x (sub1 hx)).mono sub1)).sub
        ((hasDerivAt_id x).const_mul rho).hasDerivWithinAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (d x hx).continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).mono interior_subset) (fun x hx => ?_)
    have Gx := G_pos hM (T x)
    have : (G M (T x))⁻¹ * g x (T x) ≤ rho := by
      rw [inv_mul_le_iff₀ Gx, mul_comm]; exact three x (interior_subset hx)
    linarith
  have fin := acc (left_mem_Icc.mpr hx1.1) (right_mem_Icc.mpr hx1.1) hx1.1
  have Θ0 : Θ M 0 = 0 := by simp [Θ]
  simp only [T0, Θ0, mul_zero, sub_zero, Tx1] at fin
  have : rho * x1 ≤ rho := mul_le_of_le_one_right rho0 (hx1.2.trans hxs.2)
  show Θ M N ≤ rho
  linarith

/-- Least ratio in the class of all continuous laws. -/
theorem least_ratio_continuous (hM : Masses M R) (a0 : 0 < a)
    (hA : ∀ m ∈ M, Icc a (R * a / m) ⊆ A m) (Apos : ∀ m ∈ M, A m ⊆ Ioi 0)
    (e0 : 0 < eps) (e1 : eps < 1) :
    IsLeast {rho | ∃ Phi, Continuous0 Phi ∧ HasRatioA M A eps Phi rho} (I M R eps) := by
  refine ⟨?_, fun rho ⟨Phi, c, r⟩ => lower_bound_continuous hM a0 hA e0 e1 c r⟩
  obtain ⟨Phi, ad, r⟩ := (least_ratio_general hM a0 hA Apos e0 e1).1
  exact ⟨Phi, ⟨ad.cont, ad.nonneg⟩, r⟩

end ImpactGeneral
