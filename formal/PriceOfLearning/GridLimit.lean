import PriceOfLearning.CountingSharpPrice

/-!
# The grid constant tends to the continuum constant

For continuous nondecreasing nonnegative demand `f` and information rate `g` on `[a, b]` in log-dose, the scaled
grid price `kstar` of `CountingSharpPrice` converges as the grid is refined. This is a limit of constants, taken
after the limit in `L` and `M`. It gives no controller or lower bound in continuous time.
-/

open Finset Real MeasureTheory Set intervalIntegral Filter
open scoped Topology
open DiscreteLowerBound (info1)
open CountingSharpPrice (Jc kstar)

namespace GridLimit

/-- `min x (1/J)`, with the value `x` at `J = 0`, written continuously. -/
noncomputable def Phi (x J : ℝ) : ℝ := x / max 1 (x * J)

lemma Phi_eq {x J : ℝ} (hx : 0 ≤ x) (hJ : 0 ≤ J) :
    Phi x J = if J = 0 then x else min x (1 / J) := by
  unfold Phi
  split_ifs with h
  · rw [h, mul_zero, max_eq_left zero_le_one, div_one]
  have hJ' : 0 < J := lt_of_le_of_ne hJ (Ne.symm h)
  rcases le_total (x * J) 1 with h1 | h1
  · rw [max_eq_left h1, div_one, min_eq_left]
    rwa [le_div_iff₀ hJ']
  · have hx' : 0 < x := by
      rcases hx.lt_or_eq with h2 | h2
      · exact h2
      · rw [← h2, zero_mul] at h1; linarith
    rw [max_eq_right h1, min_eq_right (by rwa [div_le_iff₀ hJ'])]
    field_simp

lemma Phi_nonneg {x J : ℝ} (hx : 0 ≤ x) : 0 ≤ Phi x J :=
  div_nonneg hx (le_trans zero_le_one (le_max_left _ _))

lemma Phi_le_left {x J : ℝ} (hx : 0 ≤ x) : Phi x J ≤ x :=
  div_le_self hx (le_max_left _ _)

lemma Phi_anti {x J J' : ℝ} (hx : 0 ≤ x) (h : J ≤ J') : Phi x J' ≤ Phi x J :=
  div_le_div_of_nonneg_left hx (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left h hx))

lemma Phi_shift {x J e F : ℝ} (hx : 0 ≤ x) (hxF : x ≤ F) (he : 0 ≤ e) :
    Phi x J - F ^ 2 * e ≤ Phi x (J + e) := by
  unfold Phi
  set m1 := max 1 (x * J) with hm1
  set m2 := max 1 (x * (J + e)) with hm2
  have h1 : 1 ≤ m1 := le_max_left _ _
  have h2 : 1 ≤ m2 := le_max_left _ _
  have h3 : m2 ≤ m1 + x * e := by
    refine max_le (le_add_of_le_of_nonneg h1 (mul_nonneg hx he)) ?_
    rw [mul_add]; exact add_le_add (le_max_right _ _) le_rfl
  have h4 : x / m1 - x / m2 ≤ x * (x * e) := by
    have e1 : x / m1 - x / m2 = x * ((m2 - m1) / (m1 * m2)) := by
      have : m1 ≠ 0 := by linarith
      have : m2 ≠ 0 := by linarith
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hx
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ m1 * m2 := one_le_mul_of_one_le_of_one_le h1 h2
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hx he)
    linarith
  have h5 : x * (x * e) ≤ F ^ 2 * e := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxF 2) he
    nlinarith
  linarith

variable (f g : ℝ → ℝ) (a b : ℝ)

noncomputable def J (t : ℝ) : ℝ := ∫ u in a..t, g u

noncomputable def phi (t : ℝ) : ℝ := Phi (f t) (J g a t)

noncomputable def kappa : ℝ := sSup (phi f g a '' Icc a b)

noncomputable def step (N : ℕ) : ℝ := (b - a) / N

noncomputable def node (N r : ℕ) : ℝ := a + r * step a b N

noncomputable def kappaN (N : ℕ) : ℝ :=
  (range (N+1)).sup' (nonempty_range_iff.2 (Nat.succ_ne_zero N))
    (fun r => Phi (f (node a b N r))
      (step a b N * ∑ i ∈ range (r+1), g (node a b N i)))

/-- Grid sensor. -/
noncomputable def thetaN (τ : ℝ) (N : ℕ) (r : ℤ) : ℝ :=
  if r < 0 then 0 else 1 - Real.exp (-(τ * g (node a b N (min r.toNat N))))

/-- Grid demand, per unit `L`, in observation steps. -/
noncomputable def kN (τ : ℝ) (N : ℕ) (r : ℤ) : ℝ :=
  if r < 0 then 0 else step a b N * f (node a b N (min r.toNat N)) / τ

variable (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
variable (hfm : MonotoneOn f (Icc a b)) (hgm : MonotoneOn g (Icc a b))
variable (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t)

include hab in
lemma node_mem {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) : node a b N r ∈ Icc a b := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 ≤ step a b N := div_nonneg (by linarith) hN'.le
  have h1 : (r:ℝ) * step a b N ≤ N * step a b N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hs
  have h2 : (N:ℝ) * step a b N = b - a := by unfold step; field_simp
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hs
  unfold node
  exact ⟨by linarith, by linarith⟩

include hab hgc in
lemma J_cont : ContinuousOn (J g a) (Icc a b) := by
  have := continuousOn_primitive_interval (f := g) (μ := volume) (a := a) (b := b)
    (by rw [uIcc_of_le hab.le]; exact hgc.integrableOn_Icc)
  rwa [uIcc_of_le hab.le] at this

include hg0 in
lemma J_nonneg {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ J g a t :=
  integral_nonneg ht.1 (fun u hu => hg0 u ⟨hu.1, hu.2.trans ht.2⟩)

include hgc hg0 in
lemma J_mono {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : s ≤ t) :
    J g a s ≤ J g a t := by
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable g volume x y := by
    intro x y hx hxy hy
    refine ContinuousOn.intervalIntegrable (hgc.mono ?_)
    rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy
  have h1 := integral_add_adjacent_intervals (hi a s le_rfl hs.1 hs.2) (hi s t hs.1 h ht.2)
  have h2 : 0 ≤ ∫ u in s..t, g u :=
    integral_nonneg h (fun u hu => hg0 u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
  unfold J; linarith

include hab hfc hgc hf0 hg0 in
lemma phi_cont : ContinuousOn (phi f g a) (Icc a b) := by
  have h1 : ContinuousOn (fun t => f t * J g a t) (Icc a b) := hfc.mul (J_cont g a b hab hgc)
  have h2 : ContinuousOn (fun t => max (1:ℝ) (f t * J g a t)) (Icc a b) :=
    (continuous_const.max continuous_id).comp_continuousOn h1
  exact hfc.div h2 (fun t _ => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')

include hab hfc hgc hf0 hg0 in
lemma phi_le_kappa {t : ℝ} (ht : t ∈ Icc a b) : phi f g a t ≤ kappa f g a b :=
  le_csSup (isCompact_Icc.bddAbove_image (phi_cont f g a b hab hfc hgc hf0 hg0))
    ⟨t, ht, rfl⟩

/-- Riemann sums of a monotone function. -/
lemma riemann (hgm : MonotoneOn g (Icc a b)) (h : ℝ) (hh : 0 < h) (r : ℕ)
    (hr : a + r * h ≤ b) :
    J g a (a + r * h) ≤ h * ∑ i ∈ range (r+1), g (a + i * h)
      ∨ g a < 0 := by
  rcases lt_or_ge (g a) 0 with hneg | hpos
  · exact Or.inr hneg
  left
  set F : ℝ → ℝ := fun u => g (a + h * u) with hF
  have hmono : MonotoneOn F (Icc 0 (0 + (r:ℝ))) := by
    intro x hx y hy hxy
    rw [zero_add] at hx hy
    have hmem : ∀ z ∈ Icc (0:ℝ) r, a + h * z ∈ Icc a b := fun z hz => by
      have h1 := mul_nonneg hh.le hz.1
      have h2 := mul_le_mul_of_nonneg_left hz.2 hh.le
      exact ⟨by linarith, by linarith [mul_comm h (r:ℝ)]⟩
    exact hgm (hmem x hx) (hmem y hy) (by have := mul_le_mul_of_nonneg_left hxy hh.le; linarith)
  have h1 := hmono.integral_le_sum
  rw [zero_add, hF, intervalIntegral.integral_comp_add_mul g hh.ne' a, mul_zero, add_zero,
    smul_eq_mul, mul_comm h (r:ℝ)] at h1
  rw [inv_mul_le_iff₀ hh] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hh.le)
  rw [sum_range_succ' (fun i : ℕ => g (a + i * h))]
  have e : ∑ i ∈ range r, g (a + h * (0 + ((i + 1 : ℕ) : ℝ)))
      = ∑ i ∈ range r, g (a + ((i+1 : ℕ) : ℝ) * h) :=
    sum_congr rfl (fun i _ => by rw [zero_add, mul_comm])
  rw [e]
  simpa using hpos

lemma riemann' (hgm : MonotoneOn g (Icc a b)) (h : ℝ) (hh : 0 < h) (r : ℕ)
    (hr : a + r * h ≤ b) :
    h * ∑ i ∈ range r, g (a + i * h) ≤ J g a (a + r * h) := by
  set F : ℝ → ℝ := fun u => g (a + h * u) with hF
  have hmono : MonotoneOn F (Icc 0 (0 + (r:ℝ))) := by
    intro x hx y hy hxy
    rw [zero_add] at hx hy
    have hmem : ∀ z ∈ Icc (0:ℝ) r, a + h * z ∈ Icc a b := fun z hz => by
      have h1 := mul_nonneg hh.le hz.1
      have h2 := mul_le_mul_of_nonneg_left hz.2 hh.le
      exact ⟨by linarith, by linarith [mul_comm h (r:ℝ)]⟩
    exact hgm (hmem x hx) (hmem y hy) (by have := mul_le_mul_of_nonneg_left hxy hh.le; linarith)
  have h1 := hmono.sum_le_integral
  rw [zero_add, hF, intervalIntegral.integral_comp_add_mul g hh.ne' a, mul_zero, add_zero,
    smul_eq_mul, mul_comm h (r:ℝ)] at h1
  have e : ∑ i ∈ range r, g (a + h * (0 + ((i : ℕ) : ℝ))) = ∑ i ∈ range r, g (a + (i:ℝ) * h) :=
    sum_congr rfl (fun i _ => by rw [zero_add, mul_comm])
  rw [e] at h1
  rwa [le_inv_mul_iff₀ hh] at h1

include hab hgm hg0 in
lemma sum_bounds {N r : ℕ} (hN : 0 < N) (hr : r ≤ N) :
    J g a (node a b N r) ≤ step a b N * ∑ i ∈ range (r+1), g (node a b N i) ∧
    step a b N * ∑ i ∈ range (r+1), g (node a b N i)
      ≤ J g a (node a b N r) + g b * step a b N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < step a b N := div_pos (by linarith) hN'
  have hmem := node_mem a b hab hN hr
  unfold node at hmem ⊢
  constructor
  · rcases riemann g a b hgm _ hs r hmem.2 with h | h
    · exact h
    · exact absurd (hg0 a (left_mem_Icc.2 hab.le)) (not_le.2 h)
  · rw [sum_range_succ, mul_add]
    refine add_le_add (riemann' g a b hgm _ hs r hmem.2) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hgm hmem (right_mem_Icc.2 hab.le) hmem.2) hs.le

include hab hfc hgc hfm hgm hf0 hg0 in
/-- The grid constants converge to the continuum constant. -/
theorem tendsto_kappaN : Tendsto (kappaN f g a b) atTop (𝓝 (kappa f g a b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbm : b ∈ Icc a b := right_mem_Icc.2 hab.le
  set F := f b with hF
  have hF0 : 0 ≤ F := hf0 b hbm
  have hG0 : 0 ≤ g b := hg0 b hbm
  -- the supremum is attained
  have hc := phi_cont f g a b hab hfc hgc hf0 hg0
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le) hc
  have hk : kappa f g a b = phi f g a ts := by
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.2 hab.le).image _) ?_)
      (phi_le_kappa f g a b hab hfc hgc hf0 hg0 hts)
    rintro y ⟨t, ht, rfl⟩; exact hmax ht
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/3) (by positivity)
  set C := F ^ 2 * g b with hC
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg _) hG0
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max ((b-a)/δ) ((b-a) * C * 3 / ε))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hNpos
  have hNN : (N0:ℝ) ≤ N := by exact_mod_cast (show N0 ≤ N by omega)
  have hs : 0 < step a b N := div_pos (by linarith) hN'
  have hsδ : step a b N < δ := by
    have h1 : (b-a)/δ < N := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN0) hNN
    rw [div_lt_iff₀ hδ] at h1
    unfold step; rw [div_lt_iff₀ hN']; linarith
  have hsC : step a b N * C < ε/3 := by
    have h1 : (b-a) * C * 3 / ε < N := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) hNN
    rw [div_lt_iff₀ hε] at h1
    unfold step
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN']; linarith
  -- upper bound
  have hup : kappaN f g a b N ≤ kappa f g a b := by
    refine sup'_le _ _ (fun r hr => ?_)
    have hr' : r ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hm := node_mem a b hab hNpos hr'
    exact (Phi_anti (hf0 _ hm) (sum_bounds g a b hab hgm hg0 hNpos hr').1).trans
      (phi_le_kappa f g a b hab hfc hgc hf0 hg0 hm)
  -- lower bound at the node just below the maximiser
  set r := ⌊(ts - a) / step a b N⌋₊ with hr
  have hq : 0 ≤ (ts - a) / step a b N := div_nonneg (by linarith [hts.1]) hs.le
  have hr1 : (r:ℝ) * step a b N ≤ ts - a := by
    have := Nat.floor_le hq
    rwa [← hr, le_div_iff₀ hs] at this
  have hr2 : ts - a < (r+1) * step a b N := by
    have := Nat.lt_floor_add_one ((ts - a) / step a b N)
    rwa [← hr, div_lt_iff₀ hs] at this
  have hrN : r ≤ N := by
    have h1 : (b - a) / step a b N = N := by
      unfold step
      have : b - a ≠ 0 := by linarith
      field_simp
    have h2 : (ts - a) / step a b N ≤ (b - a) / step a b N :=
      div_le_div_of_nonneg_right (by linarith [hts.2]) hs.le
    rw [h1] at h2
    exact_mod_cast (Nat.floor_le hq).trans h2
  have hm := node_mem a b hab hNpos hrN
  have hdist : dist (node a b N r) ts < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]; unfold node
    exact ⟨by linarith, by linarith⟩
  have h3 := hu _ hm _ hts hdist
  rw [Real.dist_eq, abs_sub_lt_iff] at h3
  have hlo : phi f g a (node a b N r) - C * step a b N ≤ kappaN f g a b N := by
    refine le_trans ?_ (le_sup' (fun r => Phi (f (node a b N r))
      (step a b N * ∑ i ∈ range (r+1), g (node a b N i)))
      (mem_range.2 (Nat.lt_succ_of_le hrN)))
    have hfF : f (node a b N r) ≤ F := hfm hm hbm hm.2
    have h4 := Phi_shift (J := J g a (node a b N r)) (e := g b * step a b N) (hf0 _ hm) hfF
      (mul_nonneg hG0 hs.le)
    have h5 := Phi_anti (hf0 _ hm) (sum_bounds g a b hab hgm hg0 hNpos hrN).2
    have e : C * step a b N = F^2 * (g b * step a b N) := by rw [hC]; ring
    rw [e]
    exact h4.trans h5
  rw [Real.dist_eq, abs_sub_lt_iff, hk]
  rw [hk] at hup
  constructor
  · linarith
  · nlinarith [h3.2]

include hab hg0 in
/-- The scaled grid price is exactly `kappaN`. -/
theorem scaled_kstar {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 0 < N)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    τ * kstar (thetaN g a b τ N) (kN f a b τ N) (N+1) (Nat.succ_pos N) / step a b N
      = kappaN f g a b N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < step a b N := div_pos (by linarith) hN'
  set c := τ / step a b N with hc
  have hc0 : 0 < c := div_pos hτ hs
  have hterm : ∀ r ∈ range (N+1),
      c * (if Jc (thetaN g a b τ N) r = 0 then kN f a b τ N r
          else min (kN f a b τ N r) (1 / Jc (thetaN g a b τ N) r))
      = Phi (f (node a b N r)) (step a b N * ∑ i ∈ range (r+1), g (node a b N i)) := by
    intro r hr
    have hr' : r ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hr)
    have hm := node_mem a b hab hN hr'
    set S := ∑ i ∈ range (r+1), g (node a b N i) with hS
    have hS0 : 0 ≤ S := sum_nonneg (fun i hi => hg0 _ (node_mem a b hab hN (by
      have := mem_range.1 hi; omega)))
    have hJ : Jc (thetaN g a b τ N) r = τ * S := by
      unfold CountingSharpPrice.Jc
      rw [hS, mul_sum]
      refine sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ N := by have := mem_range.1 hi; omega
      unfold DiscreteLowerBound.info1 thetaN
      rw [if_neg (not_lt.2 (Int.natCast_nonneg i)), Int.toNat_natCast, min_eq_left hi',
        sub_sub_cancel, Real.log_exp, neg_neg]
    have hk : kN f a b τ N r = step a b N * f (node a b N r) / τ := by
      unfold kN
      rw [if_neg (not_lt.2 (Int.natCast_nonneg r)), Int.toNat_natCast, min_eq_left hr']
    have hx : 0 ≤ f (node a b N r) := hf0 _ hm
    have e1 : c * kN f a b τ N r = f (node a b N r) := by
      rw [hk, hc]; field_simp
    rw [Phi_eq hx (mul_nonneg hs.le hS0), hJ]
    by_cases hz : S = 0
    · rw [if_pos (by rw [hz, mul_zero]), if_pos (by rw [hz, mul_zero])]; exact e1
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
      rw [if_neg (mul_pos hτ hSpos).ne', if_neg (mul_pos hs hSpos).ne',
        mul_min_of_nonneg _ _ hc0.le, e1]
      congr 1
      rw [hc]; field_simp
  have e : τ * kstar (thetaN g a b τ N) (kN f a b τ N) (N+1) (Nat.succ_pos N) / step a b N
      = c * kstar (thetaN g a b τ N) (kN f a b τ N) (N+1) (Nat.succ_pos N) := by
    rw [hc]; ring
  rw [e]
  unfold CountingSharpPrice.kstar kappaN
  rw [mul₀_sup' hc0.le]
  exact sup'_congr _ rfl hterm

include hab hfc hgc hfm hgm hf0 hg0 in
/-- **The price of the grid model tends to the continuum constant.** -/
theorem tendsto_kstar (τ : ℕ → ℝ) (hτ : ∀ N, 0 < τ N) :
    Tendsto (fun N => τ N * kstar (thetaN g a b (τ N) N) (kN f a b (τ N) N) (N+1)
      (Nat.succ_pos N) / step a b N) atTop (𝓝 (kappa f g a b)) := by
  refine (tendsto_kappaN f g a b hab hfc hgc hfm hgm hf0 hg0).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (scaled_kstar f g a b hab hg0 (hτ N) hN hf0).symm

include hab hfm hgm hf0 hg0 in
/-- The grid sensor and demand satisfy the hypotheses of `sharp_upper` / `sharp_lower`. -/
theorem grid_admissible {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 0 < N) :
    (∀ r, 0 ≤ thetaN g a b τ N r ∧ thetaN g a b τ N r < 1) ∧ Monotone (thetaN g a b τ N) ∧
    (∀ r < 0, thetaN g a b τ N r = 0) ∧ Monotone (kN f a b τ N) ∧
    (∀ r < 0, kN f a b τ N r = 0) := by
  have hm : ∀ r : ℤ, node a b N (min r.toNat N) ∈ Icc a b :=
    fun r => node_mem a b hab hN (min_le_right _ _)
  have hs : 0 ≤ step a b N := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hn : ∀ r r' : ℤ, r ≤ r' → node a b N (min r.toNat N) ≤ node a b N (min r'.toNat N) := by
    intro r r' h
    have : min r.toNat N ≤ min r'.toNat N := min_le_min (Int.toNat_le_toNat h) le_rfl
    unfold node
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 this) hs
    linarith
  have hθ : ∀ r, 0 ≤ thetaN g a b τ N r ∧ thetaN g a b τ N r < 1 := by
    intro r; unfold thetaN
    split_ifs
    · norm_num
    have h1 : Real.exp (-(τ * g (node a b N (min r.toNat N)))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hτ.le (hg0 _ (hm r))))
    have h2 := Real.exp_pos (-(τ * g (node a b N (min r.toNat N))))
    exact ⟨by linarith, by linarith⟩
  have hk : ∀ r, 0 ≤ kN f a b τ N r := by
    intro r; unfold kN
    split_ifs
    · exact le_rfl
    exact div_nonneg (mul_nonneg hs (hf0 _ (hm r))) hτ.le
  refine ⟨hθ, fun r r' h => ?_, fun r hr => if_pos hr, fun r r' h => ?_, fun r hr => if_pos hr⟩
  · by_cases hr : r < 0
    · rw [show thetaN g a b τ N r = 0 from if_pos hr]; exact (hθ r').1
    have hr' : ¬ r' < 0 := by omega
    unfold thetaN
    rw [if_neg hr, if_neg hr']
    have := mul_le_mul_of_nonneg_left (hgm (hm r) (hm r') (hn r r' h)) hτ.le
    exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg this)) 1
  · by_cases hr : r < 0
    · rw [show kN f a b τ N r = 0 from if_pos hr]; exact hk r'
    have hr' : ¬ r' < 0 := by omega
    unfold kN
    rw [if_neg hr, if_neg hr']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfm (hm r) (hm r') (hn r r' h)) hs) hτ.le

include hab hfm hgc hg0 hf0 hfc in
/-- No crossing: the price is `K_max`. -/
theorem kappa_of_slack (h : f b * J g a b ≤ 1) : kappa f g a b = f b := by
  have hbm : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hb : phi f g a b = f b := by
    unfold phi Phi; rw [max_eq_left h, div_one]
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.2 hab.le).image _) ?_)
    (hb ▸ phi_le_kappa f g a b hab hfc hgc hf0 hg0 hbm)
  rintro y ⟨t, ht, rfl⟩
  exact (Phi_le_left (hf0 t ht)).trans (hfm ht hbm ht.2)

include hab hfm hgc hg0 hf0 hfc in
/-- Crossing: the price is `K(s0)` with `K(s0) J0(s0) = 1`, and equals `inf max{K, 1/J0}`. -/
theorem kappa_of_crossing (h : 1 < f b * J g a b) :
    ∃ t0 ∈ Icc a b, f t0 * J g a t0 = 1 ∧ kappa f g a b = f t0 ∧ f t0 ≤ f b ∧
      IsLeast ((fun t => max (f t) (1 / J g a t)) '' {t | t ∈ Icc a b ∧ 0 < J g a t}) (f t0) := by
  have hbm : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have ha0 : f a * J g a a = 0 := by unfold J; rw [integral_same, mul_zero]
  obtain ⟨t0, ht0, h0⟩ := intermediate_value_Icc hab.le
    (show ContinuousOn (fun t => f t * J g a t) (Icc a b) from hfc.mul (J_cont g a b hab hgc))
    (show (1:ℝ) ∈ Icc (f a * J g a a) (f b * J g a b) from ⟨by rw [ha0]; exact zero_le_one, h.le⟩)
  change f t0 * J g a t0 = 1 at h0
  have hJ0 : 0 < J g a t0 := by
    refine lt_of_le_of_ne (J_nonneg g a b hg0 ht0) (fun e => ?_)
    rw [← e, mul_zero] at h0; exact zero_ne_one h0
  have hinv : 1 / J g a t0 = f t0 := by
    rw [div_eq_iff hJ0.ne', h0]
  have hphi0 : phi f g a t0 = f t0 := by
    unfold phi Phi; rw [h0, max_self, div_one]
  refine ⟨t0, ht0, h0, ?_, hfm ht0 hbm ht0.2, ?_, ?_⟩
  · refine le_antisymm (csSup_le ((Set.nonempty_Icc.2 hab.le).image _) ?_)
      (hphi0 ▸ phi_le_kappa f g a b hab hfc hgc hf0 hg0 ht0)
    rintro y ⟨t, ht, rfl⟩
    rcases le_total t t0 with hle | hle
    · exact (Phi_le_left (hf0 t ht)).trans (hfm ht ht0 hle)
    have hJt : 0 < J g a t := lt_of_lt_of_le hJ0 (J_mono g a b hgc hg0 ht0 ht hle)
    have h1 : phi f g a t ≤ 1 / J g a t := by
      unfold phi
      rw [Phi_eq (hf0 t ht) hJt.le, if_neg hJt.ne']
      exact min_le_right _ _
    refine h1.trans ?_
    rw [← hinv]
    exact one_div_le_one_div_of_le hJ0 (J_mono g a b hgc hg0 ht0 ht hle)
  · exact ⟨t0, ⟨ht0, hJ0⟩, by simp only [hinv, max_self]⟩
  · rintro y ⟨t, ⟨ht, hJt⟩, rfl⟩
    rcases le_total t0 t with hle | hle
    · exact le_trans (hfm ht0 ht hle) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [← hinv]
      exact one_div_le_one_div_of_le hJt (J_mono g a b hgc hg0 ht ht0 hle)

/-- `J0` in the dose variable. -/
theorem J0_eq (D0 : ℝ → ℝ) {smin smax s : ℝ} (h0 : 0 < smin) (hs : s ∈ Icc smin smax)
    (hD : ContinuousOn D0 (Icc smin smax)) :
    ∫ r in smin..s, D0 r / r = J (fun t => D0 (Real.exp t)) (Real.log smin) (Real.log s) := by
  have hs0 : 0 < s := lt_of_lt_of_le h0 hs.1
  have hlog : Real.log smin ≤ Real.log s := Real.log_le_log h0 hs.1
  have himg : Real.exp '' uIcc (Real.log smin) (Real.log s) ⊆ Icc smin smax := by
    rintro y ⟨t, ht, rfl⟩
    rw [uIcc_of_le hlog] at ht
    have h1 := Real.exp_le_exp.2 ht.1
    have h2 := Real.exp_le_exp.2 ht.2
    rw [Real.exp_log h0] at h1
    rw [Real.exp_log hs0] at h2
    exact ⟨h1, h2.trans hs.2⟩
  have h := intervalIntegral.integral_comp_mul_deriv' (a := Real.log smin) (b := Real.log s)
    (f := Real.exp) (f' := Real.exp) (g := fun r => D0 r / r)
    (fun t _ => Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn
    ((hD.div continuousOn_id (fun r hr => (lt_of_lt_of_le h0 hr.1).ne')).mono himg)
  rw [Real.exp_log h0, Real.exp_log hs0] at h
  rw [← h]
  unfold J
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  show D0 (Real.exp t) / Real.exp t * Real.exp t = D0 (Real.exp t)
  rw [div_mul_cancel₀ _ (Real.exp_ne_zero t)]

end GridLimit
