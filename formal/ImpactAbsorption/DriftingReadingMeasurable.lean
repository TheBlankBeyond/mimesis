import ImpactAbsorption.DriftingReadingReduced

/-!
# Drifting speed reading with switching controllers

Commands are only integrable along runs and the force limit is required almost everywhere.
-/

namespace ImpactSwitching

open Real Set ImpactCore MeasureTheory Filter Topology

variable {C : (ℝ → ℝ) → ℝ → ℝ} {g m R X eps rho : ℝ} {u y : ℝ → ℝ}

def Causal (C : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ y y' : ℝ → ℝ, ∀ x, (∀ s ∈ Icc 0 x, y s = y' s) → C y x = C y' x

/-- A closed-loop run of body `m` on `[0, X]`. -/
structure Run (C : (ℝ → ℝ) → ℝ → ℝ) (g m X : ℝ) (u y : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable (C y) volume 0 X
  speed : ∀ s ∈ Icc 0 X, u s = exp (-((∫ t in (0:ℝ)..s, C y t) / m))
  read : ∀ s ∈ Icc 0 X, u s * exp (-g) ≤ y s ∧ y s ≤ u s * exp g

structure Device (C : (ℝ → ℝ) → ℝ → ℝ) (g R eps rho : ℝ) : Prop where
  causal : Causal C
  nonneg : ∀ y x, 0 ≤ C y x
  frozen_int : IntervalIntegrable (C (fun _ => exp (-g))) volume 0 1
  limit : ∀ m ∈ Icc 1 R, ∀ X ∈ Icc (0:ℝ) 1, ∀ u y, Run C g m X u y →
    ∀ᵐ x ∂(volume.restrict (Icc 0 X)), C y x * u x ≤ rho * m
  stop : ∀ m ∈ Icc 1 R, ∀ u y, Run C g m 1 u y → u 1 ≤ eps
  /-- After any legitimate frozen prefix the loop of the heaviest body has a run. -/
  solvable : ∀ x ∈ Icc (0:ℝ) 1,
    (∫ t in (0:ℝ)..x, C (fun _ => exp (-g)) t) ≤ 2 * g * R →
    ∃ u y, Run C g R 1 u y ∧ ∀ s ∈ Icc 0 x, y s = exp (-g)

/-- `H ≤ rho ψ(∫H)` a.e. gives `∫₀^{∫₀¹H} 1/ψ ≤ rho`, for merely integrable `H`. -/
lemma accounting_ae {H ψ : ℝ → ℝ} {rho : ℝ} (Hi : IntervalIntegrable H volume 0 1)
    (H0 : ∀ x, 0 ≤ H x) (ψc : Continuous ψ) (ψp : ∀ T, 0 < ψ T) (ψm : Monotone ψ) (rho0 : 0 ≤ rho)
    (b : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), H x ≤ rho * ψ (∫ t in (0:ℝ)..x, H t)) :
    ∫ s in (0:ℝ)..(∫ t in (0:ℝ)..1, H t), (ψ s)⁻¹ ≤ rho := by
  set tau := fun x => ∫ t in (0:ℝ)..x, H t with ht
  have sub : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, IntervalIntegrable H volume a b := by
    intro a ha b hb
    refine Hi.mono_set ?_
    rw [uIcc_of_le zero_le_one]
    exact (convex_Icc (0:ℝ) 1).ordConnected.uIcc_subset ha hb
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have diff : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, tau b - tau a = ∫ t in a..b, H t := by
    intro a ha b hb
    have := intervalIntegral.integral_add_adjacent_intervals (sub 0 z a ha) (sub a ha b hb)
    simp only [ht]; linarith
  have mono : MonotoneOn tau (Icc 0 1) := by
    intro a ha b hb ab
    have := diff a ha b hb
    have : 0 ≤ ∫ t in a..b, H t := intervalIntegral.integral_nonneg ab (fun t _ => H0 t)
    linarith
  have tc : ContinuousOn tau (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' Hi (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    rwa [uIcc_of_le zero_le_one] at this
  have t00 : tau 0 = 0 := by simp [ht]
  have ic : Continuous (fun s => (ψ s)⁻¹) := ψc.inv₀ (fun s => (ψp s).ne')
  set Ψ := fun w => ∫ s in (0:ℝ)..w, (ψ s)⁻¹ with hΨ
  show Ψ (tau 1) ≤ rho
  refine le_of_forall_pos_le_add (fun eta eta0 => ?_)
  set r1 := eta / (rho + 1) with hr1
  have r10 : 0 < r1 := div_pos eta0 (by linarith)
  -- uniform continuity of ψ ∘ tau
  have uc : UniformContinuousOn (fun x => ψ (tau x)) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (ψc.comp_continuousOn tc)
  have p0 : 0 < ψ (tau 0) := ψp _
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.mp uc (r1 * ψ (tau 0)) (mul_pos r10 p0)
  obtain ⟨n, hn⟩ := exists_nat_gt (1/d)
  have n0 : (0:ℝ) < n := lt_trans (div_pos one_pos d0) hn
  have mesh : 1 / (n:ℝ) < d := by
    rw [div_lt_iff₀ d0] at hn
    rw [div_lt_iff₀ n0, mul_comm]; exact hn
  have mem : ∀ k : ℕ, k ≤ n → (k:ℝ)/n ∈ Icc (0:ℝ) 1 := fun k hk =>
    ⟨div_nonneg (Nat.cast_nonneg k) n0.le, (div_le_one n0).mpr (by exact_mod_cast hk)⟩
  have step : ∀ a ∈ Icc (0:ℝ) 1, ∀ b' ∈ Icc (0:ℝ) 1, a ≤ b' → b' - a < d →
      Ψ (tau b') - Ψ (tau a) ≤ rho * (1 + r1) * (b' - a) := by
    intro a ha b' hb ab small
    have tab := mono ha hb ab
    have pa := ψp (tau a)
    have h1 : Ψ (tau b') - Ψ (tau a) ≤ (tau b' - tau a) * (ψ (tau a))⁻¹ := by
      have e : Ψ (tau b') - Ψ (tau a) = ∫ s in (tau a)..(tau b'), (ψ s)⁻¹ :=
        intervalIntegral.integral_interval_sub_left (ic.intervalIntegrable _ _)
          (ic.intervalIntegrable _ _)
      rw [e]
      have := intervalIntegral.integral_mono_on (g := fun _ => (ψ (tau a))⁻¹) tab
        (ic.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
        (fun s hs => inv_anti₀ pa (ψm hs.1))
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    have h2 : tau b' - tau a ≤ rho * ψ (tau b') * (b' - a) := by
      rw [diff a ha b' hb]
      have ae : (fun t => H t) ≤ᵐ[volume.restrict (Icc a b')] fun _ => rho * ψ (tau b') := by
        have b1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.1 hb.2) b
        filter_upwards [b1, ae_restrict_mem measurableSet_Icc] with t h ht'
        have tI : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ht'.1, ht'.2.trans hb.2⟩
        exact h.trans (mul_le_mul_of_nonneg_left (ψm (mono tI hb ht'.2)) rho0)
      have := intervalIntegral.integral_mono_ae_restrict ab (sub a ha b' hb)
        intervalIntegrable_const ae
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h3 : ψ (tau b') ≤ (1 + r1) * ψ (tau a) := by
      have := hd b' hb a ha (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact small)
      rw [Real.dist_eq] at this
      have le0 : ψ (tau 0) ≤ ψ (tau a) := ψm (mono z ha ha.1)
      have := (le_abs_self _).trans this.le
      have := mul_le_mul_of_nonneg_left le0 r10.le
      linarith
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ pa]
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 rho0)
      (by linarith : 0 ≤ b' - a)
    exact this.trans_eq (by ring)
  have ind : ∀ k : ℕ, k ≤ n → Ψ (tau ((k:ℝ)/n)) ≤ rho * (1 + r1) * ((k:ℝ)/n) := by
    intro k
    induction k with
    | zero => intro _; simp [t00, hΨ]
    | succ k ih =>
      intro hk
      have k' : k ≤ n := Nat.le_of_succ_le hk
      have e : ((k+1 : ℕ):ℝ)/n - (k:ℝ)/n = 1/n := by push_cast; ring
      have pos : (0:ℝ) ≤ 1/n := by positivity
      have := step _ (mem k k') _ (mem (k+1) hk) (by linarith) (by rw [e]; exact mesh)
      have := ih k'
      linarith
  have last := ind n le_rfl
  rw [div_self n0.ne', mul_one] at last
  have : rho * r1 ≤ eta := by
    have h : r1 * (rho + 1) = eta := by rw [hr1]; exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  linarith

/-- The lower bound for switching controllers with integrable commands. -/
theorem drifting_reading_bound_measurable (hR : 1 ≤ R) (hg : 1/2 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ exp (-1))
    (rho0 : 0 ≤ rho) (d : Device C g R eps rho) : 1 + log R / exp 1 - eps ≤ rho := by
  have R0 : 0 < R := by linarith
  have g0 : 0 < g := by linarith
  have hM := masses_Icc hR
  set F := C (fun _ => exp (-g)) with hF
  have Fi : IntervalIntegrable F volume 0 1 := d.frozen_int
  set tf := fun x => ∫ t in (0:ℝ)..x, F t with htf
  have Fsub : ∀ x ∈ Icc (0:ℝ) 1, IntervalIntegrable F volume 0 x := fun x hx =>
    Fi.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have tfc : ContinuousOn tf (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' Fi (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    rwa [uIcc_of_le zero_le_one] at this
  have tf0 : tf 0 = 0 := by simp [htf]
  have tfmono : ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 x, tf s ≤ tf x := by
    intro x hx s hs
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall (fun _ => d.nonneg _ _)) (Fsub x hx)
  have tfnn : ∀ x, 0 ≤ x → 0 ≤ tf x := fun x hx =>
    intervalIntegral.integral_nonneg hx (fun _ _ => d.nonneg _ _)
  have ex : ∃ z ∈ Icc (0:ℝ) 1, tf z ≤ 2 * g * R ∧ (z < 1 → tf z = 2 * g * R) := by
    rcases le_or_gt (tf 1) (2 * g * R) with h | h
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, h, fun c => absurd c (lt_irrefl _)⟩
    · have : 2 * g * R ∈ Icc (tf 0) (tf 1) := by
        rw [tf0]; exact ⟨by positivity, h.le⟩
      obtain ⟨z, hz, e⟩ := intermediate_value_Icc zero_le_one tfc this
      exact ⟨z, hz, e.le, fun _ => e⟩
  obtain ⟨z, hz, tz, tzeq⟩ := ex
  obtain ⟨u, y, run, froz⟩ := d.solvable z hz tz
  set H := C y with hH
  have same : ∀ x ∈ Icc 0 z, H x = F x := fun x hx =>
    d.causal y _ x (fun s hs => froz s ⟨hs.1, hs.2.trans hx.2⟩)
  set tau := fun x => ∫ t in (0:ℝ)..x, H t with htau
  have tsame : ∀ x ∈ Icc 0 z, tau x = tf x := by
    intro x hx
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hx.1] at ht
    exact same t ⟨ht.1, ht.2.trans hx.2⟩
  have Hi : IntervalIntegrable H volume 0 1 := run.integrable
  have taumono : ∀ x ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 x, tau s ≤ tau x := by
    intro x hx s hs
    refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall (fun _ => d.nonneg _ _)) (Hi.mono_set ?_)
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
  -- frozen runs, one body at a time
  have frozen : ∀ m ∈ Icc 1 R, ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) z)),
      tf x ≤ 2 * g * m → F x ≤ rho * m * exp (tf x / m) := by
    intro m hm
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    have ex : ∃ w ∈ Icc (0:ℝ) z, tf w ≤ 2 * g * m ∧ (w < z → tf w = 2 * g * m) := by
      rcases le_or_gt (tf z) (2 * g * m) with h | h
      · exact ⟨z, right_mem_Icc.mpr hz.1, h, fun c => absurd c (lt_irrefl _)⟩
      · have : 2 * g * m ∈ Icc (tf 0) (tf z) := by
          rw [tf0]; exact ⟨by positivity, h.le⟩
        obtain ⟨w, hw, e⟩ := intermediate_value_Icc hz.1 (tfc.mono (Icc_subset_Icc_right hz.2)) this
        exact ⟨w, hw, e.le, fun _ => e⟩
    obtain ⟨w, hw, tw, tweq⟩ := ex
    have wI : w ∈ Icc (0:ℝ) 1 := ⟨hw.1, hw.2.trans hz.2⟩
    have r : Run C g m w (fun s => exp (-(tf s / m))) (fun _ => exp (-g)) := by
      refine ⟨Fsub w wI, fun s _ => rfl, fun s hs => ?_⟩
      have a : 0 ≤ tf s / m := div_nonneg (tfnn s hs.1) m0.le
      have b : tf s / m ≤ 2 * g := by
        rw [div_le_iff₀ m0]; exact (tfmono w wI s hs).trans tw
      rw [← exp_add, ← exp_add]
      exact ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩
    have lim := d.limit m hm w wI _ _ r
    rw [ae_restrict_iff' measurableSet_Icc] at lim ⊢
    -- beyond w the hypothesis tf x <= 2 g m forces tf x = 2 g m, a null set for the bound
    rcases eq_or_lt_of_le hw.2 with e | lt
    · filter_upwards [lim] with x h hx _
      have := h (e ▸ hx)
      rw [← hF, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
      exact this
    have flat : ∀ᵐ x ∂volume, x ∈ Ioc w z → tf x ≤ 2 * g * m → F x = 0 := by
      set S := {x ∈ Icc w z | tf x ≤ 2 * g * m} with hS
      have Sc : IsClosed S :=
        isClosed_Icc.isClosed_le (tfc.mono (Icc_subset_Icc hw.1 hz.2)) continuousOn_const
      have Sne : S.Nonempty := ⟨w, ⟨le_rfl, hw.2⟩, tw⟩
      have Sbd : BddAbove S := ⟨z, fun x hx => hx.1.2⟩
      have vS := Sc.csSup_mem Sne Sbd
      set v := sSup S with hv
      have vI : v ∈ Icc (0:ℝ) 1 := ⟨hw.1.trans vS.1.1, vS.1.2.trans hz.2⟩
      have wv : w ≤ v := vS.1.1
      have int0 : ∫ t in w..v, F t = 0 := by
        have h1 : tf v - tf w = ∫ t in w..v, F t :=
          intervalIntegral.integral_interval_sub_left (Fsub v vI) (Fsub w wI)
        have h2 : tf w ≤ tf v := tfmono v vI w ⟨hw.1, wv⟩
        have h3 := tweq lt
        linarith [vS.2]
      have ae0 : F =ᵐ[volume.restrict (Ioc w v)] 0 := by
        refine (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae wv
          (Filter.Eventually.of_forall (fun _ => d.nonneg _ _)) ?_).mp int0
        refine Fi.mono_set ?_
        rw [uIcc_of_le wv, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hw.1 vI.2
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at ae0
      filter_upwards [ae0] with x h hx htx
      exact h ⟨hx.1, le_csSup Sbd ⟨⟨hx.1.le, hx.2⟩, htx⟩⟩
    filter_upwards [lim, flat] with x h h' hx htx
    rcases le_or_gt x w with c | c
    · have := h ⟨hx.1, c⟩
      rw [← hF, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at this
      exact this
    · rw [h' ⟨c, hx.2⟩ htx]
      exact mul_nonneg (mul_nonneg rho0 m0.le) (exp_pos _).le
  have heavy : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), H x ≤ rho * R * exp (tau x / R) := by
    have lim := d.limit R (right_mem_Icc.mpr hR) 1 (right_mem_Icc.mpr zero_le_one) u y run
    filter_upwards [lim, ae_restrict_mem measurableSet_Icc] with x h hx
    rw [← hH, run.speed x hx, ← hH, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
    exact h
  -- countably many masses at once
  set D : Set ℝ := insert R (range (fun q : ℚ => (q:ℝ)) ∩ Icc 1 R) with hD
  have Dc : D.Countable := ((countable_range _).mono inter_subset_left).insert _
  have DI : D ⊆ Icc 1 R := by
    rintro x (h | h)
    · rw [h]; exact right_mem_Icc.mpr hR
    · exact h.2
  have all : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) z)),
      ∀ m ∈ D, tf x ≤ 2 * g * m → F x ≤ rho * m * exp (tf x / m) :=
    (ae_ball_iff Dc).mpr (fun m hm => frozen m (DI hm))
  have key : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), H x ≤ rho * G (Icc 1 R) (tau x) := by
    rw [ae_restrict_iff' measurableSet_Icc] at heavy all ⊢
    filter_upwards [heavy, all] with x hh ha hx
    have T0 : 0 ≤ tau x := intervalIntegral.integral_nonneg hx.1 (fun _ _ => d.nonneg _ _)
    set T := tau x with hT
    rcases le_or_gt R T with c | c
    · have e : G (Icc 1 R) T = R * exp (T / R) := by
        refine le_antisymm (G_le hM ⟨hR, le_rfl⟩ T) ?_
        obtain ⟨mu, hmu, em⟩ := exists_min hM T
        have mu0 : 0 < mu := lt_of_lt_of_le one_pos hmu.1
        have l : log R + T / R ≤ log mu + T / mu := by
          have a := log_le_sub_one_of_pos (div_pos R0 mu0)
          rw [log_div R0.ne' mu0.ne'] at a
          have b : R * (1 / mu - 1 / R) ≤ T * (1 / mu - 1 / R) :=
            mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (one_div_le_one_div_of_le mu0 hmu.2))
          have d' : R * (1 / mu - 1 / R) = R / mu - 1 := by field_simp
          have f : T * (1 / mu - 1 / R) = T / mu - T / R := by ring
          linarith
        have := exp_le_exp.mpr l
        rw [exp_add, exp_add, exp_log R0, exp_log mu0] at this
        rw [em]; exact this
      rw [e, ← mul_assoc]; exact hh hx
    have xz : x ∈ Icc 0 z := by
      refine ⟨hx.1, ?_⟩
      by_contra hn
      push Not at hn
      have zz : z ∈ Icc 0 z := right_mem_Icc.mpr hz.1
      have h1 : tau z ≤ T := taumono x hx z ⟨hz.1, hn.le⟩
      rw [tsame z zz, tzeq (hn.trans_le hx.2)] at h1
      have : R ≤ 2 * g * R := le_mul_of_one_le_left R0.le (by linarith)
      linarith
    have Tt : T = tf x := tsame x xz
    have Hx : H x = F x := same x xz
    set m0 := max 1 T with hm0
    have m0I : m0 ∈ Icc 1 R := ⟨le_max_left _ _, max_le hR c.le⟩
    have m00 : 0 < m0 := lt_of_lt_of_le one_pos m0I.1
    have good : ∀ m ∈ D, m0 < m → H x ≤ rho * m * exp (T / m) := by
      intro m hm lt
      rw [Hx, Tt]
      refine ha xz m hm ?_
      rw [← Tt]
      have : m ≤ 2 * g * m := le_mul_of_one_le_left (by linarith [(DI hm).1]) (by linarith)
      exact ((le_max_right 1 T).trans lt.le).trans this
    have atm0 : H x ≤ rho * m0 * exp (T / m0) := by
      have cont : ContinuousAt (fun m => rho * m * exp (T / m)) m0 :=
        (continuousAt_const.mul continuousAt_id).mul
          (continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id m00.ne'))
      have near : m0 ∈ closure (D ∩ Ici m0) := by
        rcases eq_or_lt_of_le m0I.2 with e | lt
        · exact subset_closure ⟨by rw [e]; exact mem_insert _ _, self_mem_Ici⟩
        refine Metric.mem_closure_iff.mpr (fun r r0 => ?_)
        obtain ⟨q, q1, q2⟩ := exists_rat_btwn (lt_min lt (lt_add_of_pos_right m0 r0))
        have qR : (q:ℝ) ≤ R := (q2.trans_le (min_le_left _ _)).le
        refine ⟨q, ⟨mem_insert_of_mem _ ⟨⟨q, rfl⟩, m0I.1.trans q1.le, qR⟩, q1.le⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        linarith [q2.trans_le (min_le_right R (m0 + r))]
      have strict : ∀ m ∈ D ∩ Ici m0, H x ≤ rho * m * exp (T / m) := by
        rintro m ⟨hm, le⟩
        rcases eq_or_lt_of_le (show m0 ≤ m from le) with e | lt
        · -- m = m0 itself lies in D
          rw [Hx, Tt]
          refine ha xz m hm ?_
          rw [← Tt, ← e]
          have : m0 ≤ 2 * g * m0 := le_mul_of_one_le_left m00.le (by linarith)
          exact (le_max_right 1 T).trans this
        · exact good m hm lt
      haveI : (𝓝[D ∩ Ici m0] m0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp near
      exact ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall strict)
    obtain ⟨mu, hmu, em⟩ := exists_min hM T
    have mu0 : 0 < mu := lt_of_lt_of_le one_pos hmu.1
    have best : m0 * exp (T / m0) ≤ mu * exp (T / mu) := by
      have l : log m0 + T / m0 ≤ log mu + T / mu := by
        rcases le_total T 1 with c1 | c1
        · have e : m0 = 1 := max_eq_left c1
          rw [e, log_one, zero_add, div_one]
          have a := one_sub_inv_le_log_of_pos mu0
          have b : T * (1 - mu⁻¹) ≤ 1 * (1 - mu⁻¹) :=
            mul_le_mul_of_nonneg_right c1 (sub_nonneg.mpr (inv_le_one_of_one_le₀ hmu.1))
          rw [div_eq_mul_inv]; nlinarith
        · have e : m0 = T := max_eq_right c1
          have T0' : 0 < T := by linarith
          have a := log_le_sub_one_of_pos (div_pos T0' mu0)
          rw [log_div T0'.ne' mu0.ne'] at a
          rw [e, div_self T0'.ne']; linarith
      have := exp_le_exp.mpr l
      rwa [exp_add, exp_add, exp_log m00, exp_log mu0] at this
    calc H x ≤ rho * m0 * exp (T / m0) := atm0
      _ = rho * (m0 * exp (T / m0)) := by ring
      _ ≤ rho * (mu * exp (T / mu)) := mul_le_mul_of_nonneg_left best rho0
      _ = rho * G (Icc 1 R) T := by rw [em]
  have mono : StrictMono (Θ (Icc 1 R)) := strictMono_of_deriv_pos
    (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have Gm : Monotone (G (Icc 1 R)) := by
    intro a b ab
    obtain ⟨mu, hmu, em⟩ := exists_min hM b
    have mu0 : 0 < mu := lt_of_lt_of_le one_pos hmu.1
    rw [em]
    exact (G_le hM hmu a).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right ab mu0.le)) mu0.le)
  have acc := accounting_ae Hi (fun _ => d.nonneg _ _) (G_cont hM) (G_pos hM) Gm rho0 key
  have stop : R * log (1 / eps) ≤ tau 1 := by
    have a := d.stop R (right_mem_Icc.mpr hR) u y run
    rw [run.speed 1 (right_mem_Icc.mpr zero_le_one)] at a
    have := log_le_log (exp_pos _) a
    rw [log_exp, ← hH] at this
    have h : -log eps ≤ tau 1 / R := by simp only [htau]; linarith
    rw [le_div_iff₀ R0] at h
    rw [one_div, log_inv]; linarith
  rw [← I_Icc hR e0 e1]
  exact (mono.monotone stop).trans acc

/-- Finite randomisation: if the guarantees hold for every seed, so does the bound. -/
theorem drifting_reading_bound_random {S : Type*} [Finite S] [Nonempty S] {C : S → (ℝ → ℝ) → ℝ → ℝ}
    (hR : 1 ≤ R) (hg : 1/2 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) (rho0 : 0 ≤ rho)
    (d : ∀ s, Device (C s) g R eps rho) : 1 + log R / exp 1 - eps ≤ rho :=
  drifting_reading_bound_measurable hR hg e0 e1 rho0 (d (Classical.arbitrary S))

/-- Non-vacuity: a constant command is a `Device`. -/
theorem sanity_measurable (hR : 1 ≤ R) (hg : 0 ≤ g) (e0 : 0 < eps) (e1 : eps ≤ 1) :
    Device (fun _ _ => R * log (1/eps)) g R eps (R * log (1/eps)) := by
  have R0 : 0 < R := by linarith
  have k0 : 0 ≤ R * log (1/eps) :=
    mul_nonneg R0.le (log_nonneg (by rw [le_div_iff₀ e0]; linarith))
  set k := R * log (1/eps) with hk
  have I : ∀ x : ℝ, (∫ _ in (0:ℝ)..x, k) = k * x := fun x => by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => k0, intervalIntegrable_const, ?_, ?_, ?_⟩
  · intro m hm X _ u y r
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    have le1 : u x ≤ 1 := by
      rw [r.speed x hx, I, exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg k0 hx.1) m0.le
    calc k * u x ≤ k * 1 := mul_le_mul_of_nonneg_left le1 k0
      _ ≤ k * m := mul_le_mul_of_nonneg_left hm.1 k0
  · intro m hm u y r
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    rw [r.speed 1 (right_mem_Icc.mpr zero_le_one), I, mul_one]
    have : log (1/eps) ≤ k / m := by
      rw [le_div_iff₀ m0, hk, mul_comm R]
      exact mul_le_mul_of_nonneg_left hm.2 (log_nonneg (by rw [le_div_iff₀ e0]; linarith))
    calc exp (-(k/m)) ≤ exp (-log (1/eps)) := exp_le_exp.mpr (by linarith)
      _ = eps := by rw [one_div, log_inv, neg_neg, exp_log e0]
  · intro x _ tx
    rw [I] at tx
    set w := fun s => exp (-(k * s / R)) with hw
    refine ⟨w, fun s => if s ≤ x then exp (-g) else w s,
      ⟨intervalIntegrable_const, fun s _ => by rw [I], fun s hs => ?_⟩,
      fun s hs => if_pos hs.2⟩
    have a : 0 ≤ k * s / R := div_nonneg (mul_nonneg k0 hs.1) R0.le
    split_ifs with c
    · have b : k * s / R ≤ 2 * g := by
        rw [div_le_iff₀ R0]; exact (mul_le_mul_of_nonneg_left c k0).trans tx
      simp only [hw]; rw [← exp_add, ← exp_add]
      exact ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩
    · constructor
      · exact mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
      · exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp hg)

end ImpactSwitching
