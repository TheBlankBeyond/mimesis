import ImpactAbsorption.SlidingRoof

/-!
# Devices with a stored state: combs of sliding roofs
-/

namespace ImpactAbsorption

open Real Set Filter Topology ImpactCore

/-- Comb field with teeth at log-positions `S`, riding the roof profile `roof lam rho`. -/
noncomputable def comb (S : Set ℝ) (al lam rho K x u : ℝ) : ℝ :=
  K * u * (1 - exp (-(max (al - Metric.infDist (log (u / roof lam rho x) - al) S) 0)))

variable {S : Set ℝ} {al lam rho K eps e p u0 m R : ℝ}

/-- Below the tooth at `p`, down to `b`, the comb is silent, provided every other tooth is either
`2 al` below `b` or `2 al` above `p`. -/
lemma tooth_zero (al0 : 0 < al) (hp : p ∈ S) {b t : ℝ}
    (iso : ∀ j ∈ S, j ≠ p → j + 2 * al ≤ b ∨ p + 2 * al ≤ j) (h1 : b ≤ t) (h2 : t ≤ p) :
    max (al - Metric.infDist (t - al) S) 0 = 0 := by
  refine max_eq_right (sub_nonpos.mpr ?_)
  refine (Metric.le_infDist ⟨p, hp⟩).mpr (fun j hj => ?_)
  rw [Real.dist_eq]
  by_cases h : j = p
  · rw [h, abs_of_nonpos (by linarith)]; linarith
  · rcases iso j hj h with c | c
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

lemma tooth_lin (al0 : 0 < al) (hp : p ∈ S) {b t : ℝ} (bp : b ≤ p)
    (iso : ∀ j ∈ S, j ≠ p → j + 2 * al ≤ b ∨ p + 2 * al ≤ j) (h1 : p ≤ t) (h2 : t ≤ p + al) :
    max (al - Metric.infDist (t - al) S) 0 = t - p := by
  have a : Metric.infDist (t - al) S = al - (t - p) := by
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem hp).trans_eq ?_
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
    · refine (Metric.le_infDist ⟨p, hp⟩).mpr (fun j hj => ?_)
      rw [Real.dist_eq]
      by_cases h : j = p
      · rw [h, abs_of_nonpos (by linarith)]; linarith
      · rcases iso j hj h with c | c
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
  rw [a, max_eq_left (by linarith)]; ring

/-- On the tooth of `c` the comb is the roof spring `K (u - c s)`; just below it is zero. -/
lemma comb_eq (al0 : 0 < al) {b c s u x : ℝ} (b0 : 0 < b) (bc : b ≤ c)
    (hs : roof lam rho x = s) (s0 : 0 < s) (hp : log c ∈ S)
    (iso : ∀ j ∈ S, j ≠ log c → j + 2 * al ≤ log b ∨ log c + 2 * al ≤ j)
    (h1 : b * s ≤ u) (h2 : u ≤ c * exp al * s) :
    comb S al lam rho K x u = K * max (u - c * s) 0 := by
  have c0 : 0 < c := lt_of_lt_of_le b0 bc
  have u0' : 0 < u := lt_of_lt_of_le (mul_pos b0 s0) h1
  have z0 : 0 < u / s := div_pos u0' s0
  have lo : log b ≤ log (u / s) := log_le_log b0 ((le_div_iff₀ s0).mpr h1)
  have hi : log (u / s) ≤ log c + al := by
    have : u / s ≤ c * exp al := (div_le_iff₀ s0).mpr h2
    have := log_le_log z0 this
    rwa [log_mul c0.ne' (exp_pos _).ne', log_exp] at this
  unfold comb
  rw [hs]
  rcases le_total u (c * s) with h | h
  · have : log (u / s) ≤ log c := log_le_log z0 ((div_le_iff₀ s0).mpr h)
    rw [tooth_zero al0 hp iso lo this, max_eq_right (sub_nonpos.mpr h)]
    simp
  · have : log c ≤ log (u / s) := log_le_log c0 ((le_div_iff₀ s0).mpr h)
    rw [tooth_lin al0 hp (log_le_log b0 bc) iso this hi, max_eq_left (sub_nonneg.mpr h)]
    have E : exp (-(log (u / s) - log c)) = c * s / u := by
      rw [neg_sub, exp_sub, exp_log c0, exp_log z0]; field_simp
    rw [E]; field_simp

lemma comb_nonneg (K0 : 0 ≤ K) {x u : ℝ} (u0' : 0 ≤ u) : 0 ≤ comb S al lam rho K x u := by
  refine mul_nonneg (mul_nonneg K0 u0') (sub_nonneg.mpr ?_)
  rw [exp_le_one_iff]
  exact neg_nonpos.mpr (le_max_right _ _)

lemma comb_admissible (lam0 : 0 < lam) (r0 : 0 < rho) (rl : rho < 1 + log (1/lam))
    (K0 : 0 ≤ K) : Admissible (comb S al lam rho K) := by
  have sd := roof_deriv lam0 r0
  have sc : Continuous (roof lam rho) :=
    continuous_iff_continuousAt.mpr (fun x => (sd x).continuousAt)
  have santi : Antitone (roof lam rho) := by
    refine antitone_of_hasDerivAt_nonpos sd (fun x => ?_)
    exact neg_nonpos.mpr (mul_nonneg r0.le (lam0.le.trans (le_max_right _ _)))
  have L0 : 0 < 1 + log (1/lam) - rho := by linarith
  have s1 : 0 < roof lam rho 1 := by
    unfold roof
    split_ifs
    · exact exp_pos _
    · rw [mul_one]; exact mul_pos lam0 L0
  have spos : ∀ x ∈ Icc (0:ℝ) 1, 0 < roof lam rho x := fun x hx =>
    lt_of_lt_of_le s1 (santi hx.2)
  set G : ℝ → ℝ := fun t => 1 - exp (-(max (al - Metric.infDist (t - al) S) 0)) with hG
  have Gl : ∀ a b, |G a - G b| ≤ |a - b| := by
    intro a b
    have h1 : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → |exp (-y) - exp (-z)| ≤ |y - z| := by
      intro y z y0 z0
      wlog h : y ≤ z generalizing y z
      · rw [abs_sub_comm, abs_sub_comm y]; exact this z y z0 y0 (le_of_not_ge h)
      have e1 : exp (-z) = exp (-y) * exp (-(z - y)) := by rw [← exp_add]; ring_nf
      have e2 : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have e3 := add_one_le_exp (-(z - y))
      have e4 : exp (-(z - y)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have e5 : exp (-y) * (1 - exp (-(z - y))) ≤ 1 * (z - y) :=
        mul_le_mul e2 (by linarith) (by linarith) zero_le_one
      rw [abs_of_nonneg (by rw [e1]; nlinarith [exp_pos (-y)]), abs_of_nonpos (by linarith), e1]
      linarith
    have : G a - G b = exp (-(max (al - Metric.infDist (b - al) S) 0))
        - exp (-(max (al - Metric.infDist (a - al) S) 0)) := by simp only [hG]; ring
    rw [this]
    refine (h1 _ _ (le_max_right _ _) (le_max_right _ _)).trans ?_
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have : al - Metric.infDist (b - al) S - (al - Metric.infDist (a - al) S)
        = Metric.infDist (a - al) S - Metric.infDist (b - al) S := by ring
    rw [this]
    have := (Metric.lipschitz_infDist_pt S).dist_le_mul (a - al) (b - al)
    rw [Real.dist_eq, Real.dist_eq] at this
    simpa using this
  have Gc : Continuous G := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) (fun a b => ?_)).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact Gl a b
  have G01 : ∀ t, |G t| ≤ 1 := by
    intro t
    have a : exp (-(max (al - Metric.infDist (t - al) S) 0)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
    have b := exp_pos (-(max (al - Metric.infDist (t - al) S) 0))
    simp only [hG]
    rw [abs_le]; constructor <;> linarith
  have F : comb S al lam rho K = fun x u => K * u * G (log (u / roof lam rho x)) := rfl
  refine ⟨?_, fun x _ u hu => comb_nonneg K0 hu.le, fun a b a0 => ?_⟩
  · rw [F]
    refine (continuousOn_const.mul continuousOn_snd).mul (Gc.comp_continuousOn ?_)
    refine ContinuousOn.log ?_ (fun q hq => ?_)
    · exact continuousOn_snd.div (sc.comp continuous_fst).continuousOn
        (fun q hq => (spos q.1 hq.1).ne')
    · exact (div_pos hq.2 (spos q.1 hq.1)).ne'
  · set C : ℝ := K * (1 + |b| / a)
    have C0 : 0 ≤ C := mul_nonneg K0 (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) a0.le))
    refine ⟨C.toNNReal, fun x hx => LipschitzOnWith.of_dist_le_mul (fun y hy z hz => ?_)⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C C0, F]
    have s0 := spos x hx
    have y0 : 0 < y := lt_of_lt_of_le a0 hy.1
    have z0 : 0 < z := lt_of_lt_of_le a0 hz.1
    set gy := G (log (y / roof lam rho x)) with hgy
    set gz := G (log (z / roof lam rho x)) with hgz
    have dl : |log y - log z| ≤ |y - z| / a := by
      have h : ∀ y z : ℝ, a ≤ y → a ≤ z → log y - log z ≤ |y - z| / a := by
        intro y z hy hz
        have y0 : 0 < y := lt_of_lt_of_le a0 hy
        have z0 : 0 < z := lt_of_lt_of_le a0 hz
        rw [← log_div y0.ne' z0.ne']
        refine (log_le_sub_one_of_pos (div_pos y0 z0)).trans ?_
        have : y / z - 1 = (y - z) / z := by field_simp
        rw [this]
        calc (y - z) / z ≤ |y - z| / z := div_le_div_of_nonneg_right (le_abs_self _) z0.le
          _ ≤ |y - z| / a := div_le_div_of_nonneg_left (abs_nonneg _) a0 hz
      rw [abs_le]
      refine ⟨?_, h y z hy.1 hz.1⟩
      have := h z y hz.1 hy.1
      rw [abs_sub_comm] at this; linarith
    have dg : |gy - gz| ≤ |y - z| / a := by
      refine (Gl _ _).trans ?_
      rw [log_div y0.ne' s0.ne', log_div z0.ne' s0.ne']
      have : log y - log (roof lam rho x) - (log z - log (roof lam rho x)) = log y - log z := by ring
      rw [this]; exact dl
    have : K * y * gy - K * z * gz = K * ((y - z) * gy + z * (gy - gz)) := by ring
    rw [this, abs_mul, abs_of_nonneg K0]
    have zb : z ≤ |b| := hz.2.trans (le_abs_self _)
    have t1 : |(y - z) * gy| ≤ |y - z| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (G01 _)
    have t2 : |z * (gy - gz)| ≤ |b| * (|y - z| / a) := by
      rw [abs_mul, abs_of_pos z0]
      exact mul_le_mul zb dg (abs_nonneg _) (abs_nonneg _)
    have := (abs_add_le _ _).trans (add_le_add t1 t2)
    refine (mul_le_mul_of_nonneg_left this K0).trans_eq ?_
    simp only [C]; ring

/-- The statement about one arrival `(m, u0)` for a force law `Phi`. -/
def Serves (Phi : ℝ → ℝ → ℝ) (m u0 eps rho : ℝ) : Prop :=
  (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v → Phi X (v X) ≤ rho * m * u0) ∧
  (∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0) ∧ ∃ v, Motion Phi m u0 1 v

/-- Stiffness that works for every tooth (scale invariant). -/
noncomputable def stiff (al lam eps e rho R : ℝ) : ℝ :=
  2 * rho * R / (lam * min (eps - e) ((exp al - 1) * e))

lemma stiff_pos (al0 : 0 < al) (lam0 : 0 < lam) (e0 : 0 < e) (ee : e < eps) (r0 : 0 < rho)
    (R0 : 0 < R) : 0 < stiff al lam eps e rho R := by
  have : 0 < (exp al - 1) * e := mul_pos (by linarith [add_one_lt_exp al0.ne']) e0
  exact div_pos (by positivity) (mul_pos lam0 (lt_min (by linarith) this))

/-- A body whose speed lies in the band `[c lam, c]` of an isolated tooth `c` is served. -/
theorem comb_serves (al0 : 0 < al) (lam0 : 0 < lam) (lam1 : lam ≤ 1)
    (e0 : 0 < e) (ee : e < eps) (e1 : eps ≤ 1)
    {c : ℝ} (c0 : 0 < c) (hp : log c ∈ S)
    (iso : ∀ j ∈ S, j ≠ log c → j + 2 * al ≤ log u0 ∨ log c + 2 * al ≤ j)
    (cl : c * lam ≤ u0) (cu : u0 ≤ c)
    (m1 : 1 ≤ m) (mR : m ≤ R) :
    Serves (comb S al lam (1 + log (1/lam) - e)
        (stiff al lam eps e (1 + log (1/lam) - e) R)) m u0 eps (1 + log (1/lam) - e) := by
  set rho := 1 + log (1/lam) - e with hrho
  set K := stiff al lam eps e rho R with hK
  have L0 : 0 ≤ log (1/lam) := log_nonneg (by rw [le_div_iff₀ lam0]; linarith)
  have r0 : 0 < rho := by rw [hrho]; linarith
  have R0 : 0 < R := by linarith
  have m0 : 0 < m := by linarith
  have u00 : 0 < u0 := lt_of_lt_of_le (mul_pos c0 lam0) cl
  have K0 : 0 < K := stiff_pos al0 lam0 e0 ee r0 R0
  set s := roof lam rho with hs
  have sd : ∀ x, HasDerivAt s (-(rho * max (s x) lam)) x := roof_deriv lam0 r0
  have sc : Continuous s := continuous_iff_continuousAt.mpr (fun x => (sd x).continuousAt)
  have santi : Antitone s := by
    refine antitone_of_hasDerivAt_nonpos sd (fun x => ?_)
    exact neg_nonpos.mpr (mul_nonneg r0.le (lam0.le.trans (le_max_right _ _)))
  have s00 : s 0 = 1 := by
    simp only [hs, roof, mul_zero, if_pos L0, neg_zero, exp_zero]
  have s1 : s 1 = lam * e := by
    have : ¬ rho * 1 ≤ log (1/lam) := by rw [hrho]; linarith
    simp only [hs, roof, if_neg this]; rw [hrho]; ring
  have sge : ∀ x ∈ Icc (0:ℝ) 1, lam * e ≤ s x := fun x hx => s1 ▸ santi hx.2
  have spos : ∀ x ∈ Icc (0:ℝ) 1, 0 < s x := fun x hx =>
    lt_of_lt_of_le (mul_pos lam0 e0) (sge x hx)
  -- the excess allowed above the tooth
  set mn := min (eps - e) ((exp al - 1) * e) with hmn
  have x0 : 0 < (exp al - 1) * e := mul_pos (by linarith [add_one_lt_exp al0.ne']) e0
  have mn0 : 0 < mn := lt_min (by linarith) x0
  set cap := c * (lam * mn) with hcap
  have cap0 : 0 < cap := mul_pos c0 (mul_pos lam0 mn0)
  set a0 := rho * m * u0 / K with ha0
  have a00 : 0 < a0 := div_pos (mul_pos (mul_pos r0 m0) u00) K0
  have acap : a0 < cap := by
    have h1 : rho * m * u0 ≤ rho * R * c :=
      mul_le_mul (mul_le_mul_of_nonneg_left mR r0.le) cu u00.le (mul_nonneg r0.le R0.le)
    have h2 : rho * R * c < K * cap := by
      have : K * cap = 2 * (rho * R * c) := by
        rw [hK, hcap]; unfold stiff; rw [← hmn]
        field_simp
      have : 0 < rho * R * c := mul_pos (mul_pos r0 R0) c0
      linarith
    rw [ha0, div_lt_iff₀ K0, mul_comm cap]; linarith
  have capexp : ∀ x ∈ Icc (0:ℝ) 1, c * s x + cap ≤ c * exp al * s x := by
    intro x hx
    have h1 : lam * mn ≤ (exp al - 1) * s x := by
      calc lam * mn ≤ lam * ((exp al - 1) * e) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) lam0.le
        _ = (exp al - 1) * (lam * e) := by ring
        _ ≤ (exp al - 1) * s x := mul_le_mul_of_nonneg_left (sge x hx)
            (by linarith [add_one_lt_exp al0.ne'])
    have := mul_le_mul_of_nonneg_left h1 c0.le
    rw [hcap]; nlinarith
  have uc : ∀ x ∈ Icc (0:ℝ) 1, u0 * s x ≤ c * exp al * s x := fun x hx =>
    mul_le_mul_of_nonneg_right
      (cu.trans (le_mul_of_one_le_right c0.le (one_le_exp al0.le))) (spos x hx).le
  -- on the invariant region the comb is the roof spring
  have eqn : ∀ x ∈ Icc (0:ℝ) 1, ∀ u, u0 * s x ≤ u → u ≤ c * s x + cap →
      comb S al lam rho K x u = K * max (u - c * s x) 0 := fun x hx u h1 h2 =>
    comb_eq al0 u00 cu rfl (spos x hx) hp iso h1 (h2.trans (capexp x hx))
  have atlow : ∀ x ∈ Icc (0:ℝ) 1, comb S al lam rho K x (u0 * s x) = 0 := by
    intro x hx
    rw [comb_eq al0 u00 cu rfl (spos x hx) hp iso le_rfl (uc x hx),
      max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_right cu (spos x hx).le)), mul_zero]
  -- barriers valid for any function solving either the comb or the roof spring
  have barrier : ∀ X ∈ Icc (0:ℝ) 1, ∀ (Psi : ℝ → ℝ → ℝ) v, Motion Psi m u0 X v →
      (∀ x u, 0 ≤ u → 0 ≤ Psi x u) →
      (∀ x ∈ Icc (0:ℝ) 1, Psi x (u0 * s x) = 0) →
      (∀ x ∈ Icc (0:ℝ) 1, ∀ B, 0 < B → B ≤ cap → Psi x (c * s x + B) = K * B) →
      ∀ x ∈ Icc (0:ℝ) X, u0 * s x ≤ v x ∧ ∀ B, a0 < B → B ≤ cap → v x ≤ c * s x + B := by
    intro X hX Psi v mv nn z hi x hx
    have sub : Icc (0:ℝ) X ⊆ Icc 0 1 := Icc_subset_Icc_right hX.2
    have hc : ContinuousOn v (Icc 0 X) := fun y hy => (mv.ode y hy).continuousWithinAt
    have anti : AntitoneOn v (Icc 0 X) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
        (fun y hy => (mv.ode y (interior_subset hy)).mono interior_subset) (fun y hy => ?_)
      have yI := interior_subset hy
      exact neg_nonpos.mpr (div_nonneg (nn _ _ (mv.pos y yI).le) m0.le)
    have rd : ∀ y ∈ Ico (0:ℝ) X, HasDerivWithinAt v (-(Psi y (v y) / m)) (Ici y) y := fun y hy =>
      (mv.ode y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    constructor
    · refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => u0 * s y)
        (f' := fun y => u0 * -(rho * max (s y) lam)) (a := 0) (b := X)
        (continuous_const.mul sc).continuousOn
        (fun y _ => ((sd y).const_mul u0).hasDerivWithinAt) (B := v)
        (B' := fun y => -(Psi y (v y) / m)) ?_ hc rd (fun y hy eq => ?_) hx
      · show u0 * s 0 ≤ v 0
        rw [s00, mul_one, mv.init]
      · have yI := sub (Ico_subset_Icc_self hy)
        have : Psi y (v y) = 0 := by rw [← eq]; exact z y yI
        rw [this, zero_div, neg_zero]
        have : 0 < rho * max (s y) lam := mul_pos r0 (lt_of_lt_of_le lam0 (le_max_right _ _))
        have := mul_pos u00 this
        linarith
    · intro B aB Bc
      have B0 : 0 < B := lt_trans a00 aB
      have key : v x - c * s x ≤ B := by
        refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => v y - c * s y)
          (f' := fun y => -(Psi y (v y) / m) - c * -(rho * max (s y) lam)) (a := 0) (b := X)
          (hc.sub (continuous_const.mul sc).continuousOn)
          (fun y hy => (rd y hy).sub ((sd y).const_mul c).hasDerivWithinAt)
          (B := fun _ => B) (B' := fun _ => 0) ?_ continuousOn_const
          (fun y _ => (hasDerivAt_const y B).hasDerivWithinAt) (fun y hy eq => ?_) hx
        · show v 0 - c * s 0 ≤ B
          rw [s00, mul_one, mv.init]; linarith
        · have yc := Ico_subset_Icc_self hy
          have yI := sub yc
          have vy : v y = c * s y + B := by linarith
          have vu : v y ≤ u0 := mv.init ▸ anti (left_mem_Icc.mpr hX.1) yc hy.1
          have cm : c * max (s y) lam ≤ u0 := by
            rw [mul_max_of_nonneg _ _ c0.le]; exact max_le (by linarith) cl
          have P : Psi y (v y) = K * B := by rw [vy]; exact hi y yI B B0 Bc
          rw [P]
          have h0 : rho * m * u0 < K * B := by
            rw [ha0, div_lt_iff₀ K0] at aB; linarith
          have h1 : rho * u0 < K * B / m := by rw [lt_div_iff₀ m0]; linarith
          have h2 := mul_le_mul_of_nonneg_left cm r0.le
          have : c * -(rho * max (s y) lam) = -(rho * (c * max (s y) lam)) := by ring
          rw [this]; linarith
      linarith
  have combhi : ∀ x ∈ Icc (0:ℝ) 1, ∀ B, 0 < B → B ≤ cap →
      comb S al lam rho K x (c * s x + B) = K * B := by
    intro x hx B B0 Bc
    have : u0 * s x ≤ c * s x + B := by
      have := mul_le_mul_of_nonneg_right cu (spos x hx).le
      linarith
    rw [eqn x hx _ this (by linarith), add_sub_cancel_left, max_eq_left B0.le]
  -- consequences for motions of the comb
  have force : ∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion (comb S al lam rho K) m u0 X v →
      comb S al lam rho K X (v X) = K * max (v X - c * s X) 0 ∧ v X - c * s X ≤ a0 := by
    intro X hX v mv
    have b := barrier X hX _ v mv (fun x u hu => comb_nonneg K0.le hu) atlow combhi X
      (right_mem_Icc.mpr hX.1)
    refine ⟨eqn X hX _ b.1 (b.2 cap acap le_rfl), ?_⟩
    refine le_of_forall_gt_imp_ge_of_dense (fun B hB => ?_)
    have := b.2 (min B cap) (lt_min hB acap) (min_le_right _ _)
    linarith [min_le_left B cap]
  refine ⟨fun X hX v mv => ?_, fun v mv => ?_, ?_⟩
  · obtain ⟨f1, f2⟩ := force X hX v mv
    rw [f1, mul_max_of_nonneg _ _ K0.le, mul_zero]
    refine max_le ?_ (mul_nonneg (mul_nonneg r0.le m0.le) u00.le)
    rw [ha0, le_div_iff₀ K0] at f2
    linarith
  · have f2 := (force 1 (right_mem_Icc.mpr zero_le_one) v mv).2
    have h1 : cap ≤ c * lam * (eps - e) := by
      have := mul_le_mul_of_nonneg_left (min_le_left (eps - e) ((exp al - 1) * e))
        (mul_pos c0 lam0).le
      rw [hcap, hmn]; linarith
    have h2 : c * lam * eps ≤ u0 * eps := mul_le_mul_of_nonneg_right cl (by linarith)
    rw [s1] at f2
    nlinarith
  · -- solve the roof spring truncated at u0, then identify it with the comb
    set f : ℝ → ℝ → ℝ := fun t v => -(K * max (min v u0 - c * s t) 0 / m) with hf
    have fb : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, |f t v| ≤ K * u0 / m := by
      intro t ht v
      have a : 0 ≤ max (min v u0 - c * s t) 0 := le_max_right _ _
      have b : max (min v u0 - c * s t) 0 ≤ u0 :=
        max_le (by linarith [min_le_right v u0, mul_pos c0 (spos t ht)]) u00.le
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
            = -(K / m * (max (min a u0 - c * s t) 0 - max (min b u0 - c * s t) 0)) := by
          simp only [hf]; ring
        rw [this, abs_neg, abs_mul, abs_of_pos (div_pos K0 m0)]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg K0.le m0.le)
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have : min a u0 - c * s t - (min b u0 - c * s t) = min a u0 - min b u0 := by ring
        rw [this]
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
      · exact ((continuous_const.mul ((continuous_const.sub (continuous_const.mul sc)).max
          continuous_const)).div_const m).neg.continuousOn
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
    have rd : ∀ y ∈ Ico (0:ℝ) 1, HasDerivWithinAt v (f y (v y)) (Ici y) y := fun y hy =>
      (hv y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    have vge : ∀ x ∈ Icc (0:ℝ) 1, u0 * s x ≤ v x := by
      intro x hx
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun y => u0 * s y)
        (f' := fun y => u0 * -(rho * max (s y) lam)) (a := 0) (b := 1)
        (continuous_const.mul sc).continuousOn
        (fun y _ => ((sd y).const_mul u0).hasDerivWithinAt) (B := v)
        (B' := fun y => f y (v y)) ?_ vc rd (fun y hy eq => ?_) hx
      · show u0 * s 0 ≤ v 0
        rw [s00, mul_one, v0']
      · have yI := Ico_subset_Icc_self hy
        have : f y (v y) = 0 := by
          have : min (v y) u0 - c * s y ≤ 0 := by
            have := mul_le_mul_of_nonneg_right cu (spos y yI).le
            have := min_le_left (v y) u0
            linarith
          simp only [hf, max_eq_right this, mul_zero, zero_div, neg_zero]
        rw [this]
        have : 0 < rho * max (s y) lam := mul_pos r0 (lt_of_lt_of_le lam0 (le_max_right _ _))
        have := mul_pos u00 this
        linarith
    have vpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x := fun x hx =>
      lt_of_lt_of_le (mul_pos u00 (spos x hx)) (vge x hx)
    have mv : Motion (fun x u => K * max (u - c * s x) 0) m u0 1 v := by
      refine ⟨v0', vpos, fun x hx => ?_⟩
      have d := hv x hx
      have e' : f x (v x) = -(K * max (v x - c * s x) 0 / m) := by
        simp only [hf, min_eq_left (vle x hx)]
      rwa [e'] at d
    have b := barrier 1 (right_mem_Icc.mpr zero_le_one) _ v mv
      (fun x u _ => mul_nonneg K0.le (le_max_right _ _))
      (fun x hx => by
        rw [max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_right cu (spos x hx).le)), mul_zero])
      (fun x _ B B0 _ => by rw [add_sub_cancel_left, max_eq_left B0.le])
    refine ⟨v, v0', vpos, fun x hx => ?_⟩
    have d := mv.ode x hx
    have h := b x hx
    rw [eqn x hx _ h.1 (h.2 cap acap le_rfl)]
    exact d

/-- One exact bit of arrival speed reaches every ratio above `1 - eps`, for every compact mass set and all speeds. -/
theorem one_bit {M : Set ℝ} {R eps rho : ℝ} (hM : Masses M R) (e0 : 0 < eps) (e1 : eps ≤ 1)
    (hr : 1 - eps < rho) :
    ∃ (q : ℝ → Fin 2) (Phi : Fin 2 → ℝ → ℝ → ℝ), (∀ j, Admissible (Phi j)) ∧
      ∀ m ∈ M, ∀ u0 > 0, Serves (Phi (q u0)) m u0 eps rho := by
  set e := (max 0 (1 - rho) + eps) / 2 with he
  have m1 : max 0 (1 - rho) < eps := max_lt e0 (by linarith)
  have e0' : 0 < e := by have := le_max_left (0:ℝ) (1 - rho); rw [he]; linarith
  have ee : e < eps := by rw [he]; linarith
  set w := rho - 1 + e with hw
  have w0 : 0 < w := by
    have := le_max_right (0:ℝ) (1 - rho)
    rw [hw, he]; linarith
  set lam := exp (-w) with hlam
  have lam0 : 0 < lam := exp_pos _
  have lam1 : lam ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have lw : log (1/lam) = w := by rw [hlam, one_div, log_inv, log_exp, neg_neg]
  have rw' : rho = 1 + log (1/lam) - e := by rw [lw, hw]; ring
  set S : ℤ → Set ℝ := fun j => Set.range (fun k : ℤ => (2 * (k:ℝ) + (j:ℝ)) * w) with hS
  set al := w / 2 with hal
  have al0 : 0 < al := by positivity
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  set K := stiff al lam eps e rho R with hK
  have K0 : 0 < K := stiff_pos al0 lam0 e0' ee (by linarith) (by linarith)
  set q : ℝ → Fin 2 := fun u => ⟨(⌈log u / w⌉ % 2).toNat, by omega⟩ with hq
  refine ⟨q, fun j => comb (S (j:ℕ)) al lam rho K, fun j => ?_, fun m hm u0 u00 => ?_⟩
  · refine comb_admissible lam0 (by linarith) (by rw [lw, hw]; linarith) K0.le
  set n := ⌈log u0 / w⌉ with hn
  set c := exp (n * w) with hc
  have jq : (((q u0 : ℕ)) : ℤ) = n % 2 := by
    show (((n % 2).toNat : ℕ) : ℤ) = n % 2
    omega
  have lc : log c = n * w := log_exp _
  have hi : log u0 ≤ n * w := by
    have := Int.le_ceil (log u0 / w)
    rwa [div_le_iff₀ w0] at this
  have lo : n * w - w < log u0 := by
    have := Int.ceil_lt_add_one (log u0 / w)
    rw [← hn] at this
    have : (n:ℝ) - 1 < log u0 / w := by linarith
    rw [lt_div_iff₀ w0] at this; nlinarith
  have cu : u0 ≤ c := by
    rw [← exp_log u00]; exact exp_le_exp.mpr hi
  have cl : c * lam ≤ u0 := by
    rw [hc, hlam, ← exp_add, ← exp_log u00]; exact exp_le_exp.mpr (by linarith)
  have hp : log c ∈ S ((q u0 : ℕ) : ℤ) := by
    refine ⟨n / 2, ?_⟩
    have h : 2 * (n / 2) + n % 2 = n := Int.mul_ediv_add_emod n 2
    have : (2 * ((n / 2 : ℤ) : ℝ) + (((q u0 : ℕ) : ℤ) : ℝ)) = (n:ℝ) := by
      rw [jq]; exact_mod_cast h
    show (2 * ((n / 2 : ℤ) : ℝ) + (((q u0 : ℕ) : ℤ) : ℝ)) * w = log c
    rw [this, lc]
  have iso : ∀ t ∈ S ((q u0 : ℕ) : ℤ), t ≠ log c →
      t + 2 * al ≤ log u0 ∨ log c + 2 * al ≤ t := by
    rintro t ⟨k, rfl⟩ ne
    obtain ⟨k0, hk0⟩ := hp
    simp only at hk0 ne ⊢
    have kk : k ≠ k0 := fun h => ne (by rw [h]; exact hk0)
    have al2 : 2 * al = w := by rw [hal]; ring
    rw [al2]
    rw [lc] at hk0 ⊢
    rcases lt_or_gt_of_ne kk with h | h
    · left
      have : (k:ℝ) + 1 ≤ k0 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * w)
      nlinarith
    · right
      have : (k0:ℝ) + 1 ≤ k := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * w)
      nlinarith
  have := comb_serves (R := R) (m := m) (eps := eps) (e := e) (S := S ((q u0 : ℕ) : ℤ)) al0 lam0 lam1
    e0' ee e1 (exp_pos _ : 0 < c) hp iso cl cu (hM.one_le m hm) (hM.le_max m hm)
  rw [← rw', ← hK] at this
  exact this

/-- For a finite speed set one memoryless law reaches every ratio above `1 - eps`. -/
theorem finite_speeds {M : Set ℝ} {R eps rho : ℝ} (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a)
    (hM : Masses M R) (e0 : 0 < eps) (e1 : eps ≤ 1) (hr : 1 - eps < rho) (hr1 : rho < 1) :
    ∃ Phi : ℝ → ℝ → ℝ, Admissible Phi ∧ ∀ m ∈ M, ∀ u0 ∈ A, Serves Phi m u0 eps rho := by
  set e := 1 - rho with he
  have e0' : 0 < e := by linarith
  have ee : e < eps := by linarith
  set S : Set ℝ := (A.image log : Set ℝ) with hS
  have sep : ∃ al : ℝ, 0 < al ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * al ≤ |a - b| := by
    set D := ((A.image log ×ˢ A.image log).filter (fun p => p.1 ≠ p.2)).image
      (fun p => |p.1 - p.2|) with hD
    have Dpos : ∀ d ∈ D, 0 < d := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    have mem : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → |a - b| ∈ D := fun a ha b hb ne =>
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ne⟩, rfl⟩
    rcases D.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun a ha b hb ne => ?_⟩
      have := mem a ha b hb ne
      rw [h] at this; simp at this
    · refine ⟨D.min' h / 4, div_pos (Dpos _ (D.min'_mem h)) (by norm_num), fun a ha b hb ne => ?_⟩
      have := D.min'_le _ (mem a ha b hb ne)
      have := Dpos _ (D.min'_mem h)
      linarith
  obtain ⟨al, al0, hsep⟩ := sep
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  have l1 : log (1/(1:ℝ)) = 0 := by simp
  have rw' : rho = 1 + log (1/(1:ℝ)) - e := by rw [l1, he]; ring
  set K := stiff al 1 eps e rho R with hK
  have K0 : 0 < K := stiff_pos al0 one_pos e0' ee (by linarith) (by linarith)
  refine ⟨comb S al 1 rho K, comb_admissible one_pos (by linarith) (by rw [l1]; linarith) K0.le,
    fun m hm a ha => ?_⟩
  have a0 := hA a ha
  have hp : log a ∈ S := Finset.mem_coe.mpr (Finset.mem_image_of_mem log ha)
  have := comb_serves (R := R) (m := m) (eps := eps) (e := e) (S := S) al0 one_pos le_rfl
    e0' ee e1 a0 hp (fun j hj ne => ?_) (by rw [mul_one]) le_rfl
    (hM.one_le m hm) (hM.le_max m hm)
  · rw [← rw', ← hK] at this
    exact this
  · rcases le_abs.mp (hsep j hj _ hp ne) with h | h
    · right; linarith
    · left; linarith

end ImpactAbsorption
