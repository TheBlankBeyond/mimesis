import ImpactAbsorption.CascadeBound

/-!
# Rate of convergence in the unlimited-mass limit
-/

namespace ImpactAbsorption

open Real Set Filter Topology ImpactCore

/-- Chernoff bound for the Gamma tail, from the integral recursion for `F`. -/
lemma gamma_tail {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    ∀ i : ℕ, ∀ y, 1 - F i y ≤ (1/(1-t))^(i+1) * exp (-(t*y)) := by
  have c0 : 0 < 1 - t := by linarith
  set c := 1/(1-t) with hc
  have c1 : 1 ≤ c := by rw [hc, le_div_iff₀ c0]; linarith
  have neg : ∀ i : ℕ, ∀ y ≤ (0:ℝ), 1 - F i y ≤ c^(i+1) * exp (-(t*y)) := by
    intro i y hy
    rw [F_zero i y hy, sub_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1)
      (one_le_exp (by have := mul_nonpos_of_nonneg_of_nonpos t0.le hy; linarith))
  intro i
  induction i with
  | zero =>
    intro y
    rcases le_total y 0 with h | h
    · exact neg 0 y h
    show 1 - (1 - exp (-(max y 0))) ≤ _
    rw [max_eq_left h, sub_sub_cancel, zero_add, pow_one]
    exact (exp_le_exp.mpr (by nlinarith : -y ≤ -(t*y))).trans
      (le_mul_of_one_le_left (exp_pos _).le c1)
  | succ i ih =>
    intro y
    rcases le_total y 0 with h | h
    · exact neg (i+1) y h
    have Fe : F (i+1) y = ∫ w in (0:ℝ)..y, F i (y - w) * exp (-w) := by
      show (∫ w in (0:ℝ)..(max y 0), F i (y - w) * exp (-w)) = _
      rw [max_eq_left h]
    have Fc : Continuous (fun w => F i (y - w)) := (F_cont i).comp (continuous_const.sub continuous_id)
    have ec : Continuous (fun w : ℝ => exp (-w)) := by fun_prop
    have I1 : ∫ w in (0:ℝ)..y, exp (-w) = 1 - exp (-y) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => -exp (-w))
        (fun w _ => by
          have := ((hasDerivAt_id w).neg.exp).neg
          refine this.congr_deriv ?_
          simp) (ec.intervalIntegrable _ _)]
      simp; ring
    set b := c^(i+1) with hb
    have I2 : ∫ w in (0:ℝ)..y, b * exp (-(t*(y-w))) * exp (-w)
        = b * c * (exp (-(t*y)) - exp (-y)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun w => -(b * c * exp (-(t*y)) * exp (-((1-t)*w))))
        (fun w _ => by
          have := (((((hasDerivAt_id w).const_mul (1-t)).neg).exp).const_mul
            (b * c * exp (-(t*y)))).neg
          refine this.congr_deriv ?_
          have e1 : exp (-(t*(y-w))) * exp (-w) = exp (-(t*y)) * exp (-((1-t)*w)) := by
            rw [← exp_add, ← exp_add]; ring_nf
          have e2 : c * (1-t) = 1 := by rw [hc]; field_simp
          simp only [id_eq, Pi.neg_apply]
          linear_combination (b * exp (-(t*y)) * exp (-((1-t)*w))) * e2 - b * e1)
        ((by fun_prop : Continuous fun w => b * exp (-(t*(y-w))) * exp (-w)).intervalIntegrable _ _)]
      have e3 : exp (-(t*y)) * exp (-((1-t)*y)) = exp (-y) := by
        rw [← exp_add]; ring_nf
      rw [mul_zero, neg_zero, exp_zero]
      linear_combination (-(b*c)) * e3
    have split : 1 - F (i+1) y = exp (-y) + ∫ w in (0:ℝ)..y, (1 - F i (y - w)) * exp (-w) := by
      have : ∫ w in (0:ℝ)..y, (1 - F i (y - w)) * exp (-w)
          = (∫ w in (0:ℝ)..y, exp (-w)) - ∫ w in (0:ℝ)..y, F i (y - w) * exp (-w) := by
        rw [← intervalIntegral.integral_sub (ec.intervalIntegrable _ _)
          (((by exact Fc.mul ec) : Continuous fun w => F i (y - w) * exp (-w)).intervalIntegrable _ _)]
        congr 1; ext w; ring
      rw [this, I1, Fe]; ring
    have mono : ∫ w in (0:ℝ)..y, (1 - F i (y - w)) * exp (-w)
        ≤ ∫ w in (0:ℝ)..y, b * exp (-(t*(y-w))) * exp (-w) :=
      intervalIntegral.integral_mono_on h
        (((continuous_const.sub Fc).mul ec).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun w => b * exp (-(t*(y-w))) * exp (-w)).intervalIntegrable _ _)
        (fun w _ => mul_le_mul_of_nonneg_right (ih (y-w)) (exp_pos _).le)
    rw [I2] at mono
    rw [split, pow_succ c (i+1), ← hb]
    have bc : 1 ≤ b * c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) c1
    have := le_mul_of_one_le_left (exp_pos (-y)).le bc
    linarith

set_option maxHeartbeats 1000000 in
/-- Rate of convergence of the lower bound. -/
theorem cascade_rate {lam eps eta : ℝ} (lam0 : 0 < lam) (lam1 : lam < 1) (e0 : 0 < eps)
    (e1 : eps < 1) (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ Phi rho, Admissible Phi → HasRatio (Icc 1 R) lam eps Phi rho →
      1 + log (1/lam) - eps - (log (1/lam)^2/2 + eta) / log R ≤ rho := by
  set L := log (1/lam) with hL
  have L0 : 0 < L := log_pos (by rw [lt_div_iff₀ lam0]; linarith)
  set de := (eta/2) / (L^2/2 + eta) with hde
  have q0 : 0 < L^2/2 + eta := by positivity
  have de0 : 0 < de := div_pos (by linarith) q0
  have de1 : de < 1 := by rw [hde, div_lt_one q0]; nlinarith
  set k := de^2/4 with hk
  have k0 : 0 < k := by positivity
  set g : ℝ → ℝ := fun y => (y+L) * (L^2/(2*((1-de)*y - 1)) + L * exp (-(k*y))) with hg
  have lim : Tendsto g atTop (𝓝 (L^2/(2*(1-de)))) := by
    have inv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have t1 : Tendsto (fun y => (1 + L * y⁻¹) * L^2 / (2 * ((1-de) - y⁻¹))) atTop
        (𝓝 ((1 + L * 0) * L^2 / (2 * ((1-de) - 0)))) := by
      refine Tendsto.div (((inv.const_mul L).const_add 1).mul_const _)
        ((inv.const_sub (1-de)).const_mul 2) ?_
      simp only [sub_zero]
      exact (mul_pos two_pos (by linarith)).ne'
    have t2 : Tendsto (fun y => L * (y * exp (-(k*y))) + L^2 * exp (-(k*y))) atTop
        (𝓝 (L * 0 + L^2 * 0)) := by
      have a : Tendsto (fun y => y * exp (-(k*y))) atTop (𝓝 0) := by
        have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k k0
        refine this.congr (fun y => ?_)
        rw [rpow_one, neg_mul]
      have b : Tendsto (fun y => exp (-(k*y))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop k0)
      exact (a.const_mul L).add (b.const_mul (L^2))
    have := t1.add t2
    have E : (1 + L * 0) * L^2 / (2 * ((1-de) - 0)) + (L * 0 + L^2 * 0) = L^2/(2*(1-de)) := by
      ring
    rw [E] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (1/(1-de))] with y y0 y1
    rw [div_lt_iff₀ (by linarith)] at y1
    have a : (1-de)*y - 1 ≠ 0 := by
      have : 0 < (1-de)*y - 1 := by linarith
      exact this.ne'
    have b : (1-de) - y⁻¹ = ((1-de)*y - 1)/y := by field_simp
    simp only [hg, b]; field_simp; try ring
  have below : L^2/(2*(1-de)) < L^2/2 + eta := by
    rw [div_lt_iff₀ (by linarith)]
    have : (L^2/2 + eta) * de = eta/2 := by rw [hde]; field_simp
    nlinarith
  set le := -log eps with hle
  have le0 : 0 < le := by
    have := log_neg e0 e1
    rw [hle]; linarith
  have ev : ∀ᶠ y in atTop, g y < L^2/2 + eta ∧ (L/le + 2)/(1-de) ≤ y :=
    (lim.eventually (gt_mem_nhds below)).and (eventually_ge_atTop _)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ev
  refine ⟨exp (max Y 0 + L), fun R hR Phi rho hP hr => ?_⟩
  have R0 : 0 < R := lt_of_lt_of_le (exp_pos _) hR
  have lR : max Y 0 + L ≤ log R := by
    have := log_le_log (exp_pos _) hR
    rwa [log_exp] at this
  have R1 : 1 ≤ R := le_trans (one_le_exp (add_nonneg (le_max_right _ _) L0.le)) hR
  set y := log R - L with hy
  have yY : Y ≤ y := by have := le_max_left Y 0; rw [hy]; linarith
  have y0 : 0 ≤ y := by have := le_max_right Y 0; rw [hy]; linarith
  obtain ⟨gy, big⟩ := hY y yY
  rw [div_le_iff₀ (by linarith)] at big
  have Le : 0 ≤ L/le := div_nonneg L0.le le0.le
  set n := ⌊(1-de)*y⌋₊ with hn
  have nle : (n:ℝ) ≤ (1-de)*y := Nat.floor_le (mul_nonneg (by linarith) y0)
  have nge : (1-de)*y - 1 ≤ n := by
    have := Nat.lt_floor_add_one ((1-de)*y)
    rw [← hn] at this; linarith
  have z1 : 1 ≤ (1-de)*y - 1 := by nlinarith
  have n1r : (1:ℝ) ≤ n := z1.trans nge
  have n1 : 1 ≤ n := by exact_mod_cast n1r
  have n0 : (0:ℝ) < n := lt_of_lt_of_le one_pos n1r
  set d := L / n with hd
  have d0 : 0 ≤ d := div_nonneg L0.le n0.le
  have ed : eps ≤ exp (-d) := by
    have h1 : L/le ≤ n := le_trans (by nlinarith) nge
    rw [div_le_iff₀ le0] at h1
    have : d ≤ le := by
      rw [hd, div_le_iff₀ n0]; linarith
    calc eps = exp (-le) := by rw [hle, neg_neg, exp_log e0]
      _ ≤ exp (-d) := exp_le_exp.mpr (by linarith)
  have main := cascade_bound_simple hP hr R1 lam0 lam1.le e0 e1 n1 (d := d) (by rw [hd, hL]) ed
  rw [← hL, ← hy] at main
  set T := exp (-(k*y)) with hT
  have tail : 1 - F (n-1) y ≤ T := by
    have t0 : 0 < de/2 := by linarith
    have t1 : de/2 < 1 := by linarith
    have h := gamma_tail t0 t1 (n-1) y
    rw [Nat.sub_add_cancel n1] at h
    refine h.trans ?_
    have c0 : 0 < 1/(1-de/2) := div_pos one_pos (by linarith)
    have lc : log (1/(1-de/2)) ≤ (de/2)/(1-de/2) := by
      refine (log_le_sub_one_of_pos c0).trans_eq ?_
      have : (1:ℝ) - de/2 ≠ 0 := by linarith
      rw [div_sub_one this, sub_sub_cancel]
    have pw : (1/(1-de/2))^n ≤ exp (n * ((de/2)/(1-de/2))) := by
      have : (1/(1-de/2))^n = exp (n * log (1/(1-de/2))) := by rw [exp_nat_mul, exp_log c0]
      rw [this]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left lc n0.le)
    refine (mul_le_mul_of_nonneg_right pw (exp_pos _).le).trans ?_
    rw [← exp_add, hT]
    refine exp_le_exp.mpr ?_
    have h2 : (n:ℝ) * ((de/2)/(1-de/2)) ≤ (de/2 - k) * y := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < 1-de/2)]
      have h3 := mul_le_mul_of_nonneg_right nle t0.le
      have h4 : (1-de)*y*(de/2) ≤ (de/2 - k)*y*(1-de/2) := by
        have : (de/2 - k)*y*(1-de/2) - (1-de)*y*(de/2) = y * (de^2/8 * de) := by rw [hk]; ring
        have : 0 ≤ y * (de^2/8 * de) := mul_nonneg y0 (mul_nonneg (by positivity) de0.le)
        linarith
      linarith
    nlinarith
  set S := (n:ℝ) * (1 - exp (-d)) with hS
  have nd : (n:ℝ) * d = L := by rw [hd]; field_simp
  have S0 : 0 ≤ S := mul_nonneg n0.le (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have SL : S ≤ L := by
    have := add_one_le_exp (-d)
    have := mul_le_mul_of_nonneg_left (by linarith : 1 - exp (-d) ≤ d) n0.le
    rw [hS]; linarith
  have Sge : L - L^2/(2*n) ≤ S := by
    have q := quadratic_le_exp_of_nonneg d0
    have p : 0 < 1 + d + d^2/2 := by positivity
    have e3 : exp (-d) ≤ 1 - d + d^2/2 := by
      have a : exp (-d) ≤ (1 + d + d^2/2)⁻¹ := by
        rw [exp_neg]; exact inv_anti₀ p q
      refine a.trans ?_
      rw [inv_le_iff_one_le_mul₀ p]
      nlinarith [sq_nonneg (d^2)]
    have := mul_le_mul_of_nonneg_left (by linarith : d - d^2/2 ≤ 1 - exp (-d)) n0.le
    have e4 : (n:ℝ) * (d - d^2/2) = L - L^2/(2*n) := by rw [hd]; field_simp
    rw [hS]; linarith
  have SF : S - L*T ≤ S * F (n-1) y := by
    have a := mul_le_mul_of_nonneg_left (by linarith : 1 - T ≤ F (n-1) y) S0
    have b := mul_le_mul_of_nonneg_right SL (exp_pos (-(k*y))).le
    rw [← hT] at b
    have c : S * (1 - T) = S - S * T := by ring
    linarith
  have frac : L^2/(2*n) ≤ L^2/(2*((1-de)*y - 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have lRpos : 0 < log R := by
    have := le_max_right Y 0; linarith
  have fin : L^2/(2*((1-de)*y - 1)) + L * T ≤ (L^2/2 + eta) / log R := by
    rw [le_div_iff₀ lRpos]
    have : log R = y + L := by rw [hy]; ring
    rw [this, mul_comm]
    exact gy.le
  linarith

end ImpactAbsorption
