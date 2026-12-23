import ImpactAbsorption.OverlapBarrier

/-!
# Optimal memoryless ratio when the arrival energies overlap

* `x ∈ [0,1]` is position along the stroke. `u` is squared speed and `u0` its value at `x = 0`.
* `M` is a compact set of masses with `1 ≤ m ≤ R` and `R ∈ M`.
* Arrivals: every `m ∈ M` with every `u0 ∈ [lam, 1]`, where `0 < lam` and `lam * R ≤ 1`.
* A law `Phi x u ≥ 0` (twice the retarding force) is continuous on `[0,1] × (0,∞)` and locally Lipschitz in `u`.
* A motion solves `du/dx = -Phi x u / m`, `u 0 = u0`, `u > 0`.
* `HasRatio … rho`: `Phi ≤ rho * m * u0` along every motion, and every motion that stays positive over the whole
  stroke ends with `u 1 ≤ eps * u0`.
* `I M R eps = ∫₀^{R log(1/eps)} dT / G T`, with `G T = inf_{m ∈ M} m * exp (T / m)`.
-/

namespace ImpactCore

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
  limit : ∀ m ∈ M, ∀ u0 ∈ Icc lam 1, ∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v →
    Phi X (v X) ≤ rho * m * u0
  stop : ∀ m ∈ M, ∀ u0 ∈ Icc lam 1, ∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0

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
  have lamA : lam ∈ Icc lam 1 := ⟨le_rfl, lam1⟩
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

/-- For masses in `[1,R]` and `lam * R ≤ 1` the optimal ratio is `1 + (log R)/e - eps`. -/
theorem least_ratio_interval {R lam eps : ℝ} (hR : 1 ≤ R) (lam0 : 0 < lam) (lamR : lam * R ≤ 1)
    (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) :
    IsLeast {rho | ∃ Phi, Admissible Phi ∧ HasRatio (Icc 1 R) lam eps Phi rho}
      (1 + log R / exp 1 - eps) := by
  have : eps < 1 := lt_of_le_of_lt e1 (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  rw [← I_Icc hR e0 e1]
  exact least_ratio (masses_Icc hR) lam0 lamR e0 this

end ImpactCore
