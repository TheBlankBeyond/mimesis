import ImpactAbsorption.CompactSpeedSets

/-!
# Lower bound for a noisy latch
-/

namespace ImpactAbsorption

open Real Set ImpactCore MeasureTheory

/-- A set on the line whose points come in clusters of diameter at most `d`, separated by more than
`G`, has density at most `d/(d+G)`. -/
lemma cluster_measure {C : Set ℝ} {d G W : ℝ} (hC : IsClosed C) (d0 : 0 ≤ d) (G0 : 0 < G) (dG : d < G)
    (chain : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≤ y → y ≤ z → y - x ≤ G → z - y ≤ G → z - x ≤ d) :
    ∀ n : ℕ, ∀ x, W - x ≤ n * G → x ≤ W + G →
      volume.real (C ∩ Icc x W) ≤ d / (d+G) * max (W - x) 0 + d := by
  have dG0 : 0 < d + G := by linarith
  have q0 : 0 ≤ d / (d+G) := div_nonneg d0 dG0.le
  have small : ∀ a a' : ℝ, a ≤ a' → a' - a ≤ d → volume.real (Icc a a') ≤ d := by
    intro a a' h1 h2
    rw [Real.volume_real_Icc_of_le h1]; exact h2
  intro n
  induction n with
  | zero =>
    intro x h _
    have : C ∩ Icc x W ⊆ Icc x x := fun t ht =>
      ⟨ht.2.1, ht.2.2.trans (by simp at h; linarith)⟩
    have := measureReal_mono this (measure_Icc_lt_top (μ := volume)).ne
    rw [Real.volume_real_Icc_of_le le_rfl, sub_self] at this
    exact this.trans (add_nonneg (mul_nonneg q0 (le_max_right _ _)) d0)
  | succ n ih =>
    intro x h hx
    have R0 : 0 ≤ d / (d+G) * max (W - x) 0 := mul_nonneg q0 (le_max_right _ _)
    rcases (C ∩ Icc x W).eq_empty_or_nonempty with he | hne
    · rw [he, measureReal_empty]; linarith
    have cpt : IsCompact (C ∩ Icc x W) := isCompact_Icc.inter_left hC
    set a := sInf (C ∩ Icc x W) with ha
    have aS : a ∈ C ∩ Icc x W := cpt.sInf_mem hne
    have cpt2 : IsCompact (C ∩ Icc a (a + d)) := isCompact_Icc.inter_left hC
    have ne2 : (C ∩ Icc a (a+d)).Nonempty := ⟨a, aS.1, le_rfl, by linarith⟩
    set a' := sSup (C ∩ Icc a (a+d)) with ha'
    have a'S : a' ∈ C ∩ Icc a (a+d) := cpt2.sSup_mem ne2
    have len : a' - a ≤ d := by linarith [a'S.2.2]
    have split : C ∩ Icc x W ⊆ Icc a a' ∪ (C ∩ Icc (a' + G) W) := by
      intro t ht
      have at' : a ≤ t := csInf_le cpt.bddBelow ht
      rcases le_or_gt t a' with c | c
      · exact Or.inl ⟨at', c⟩
      refine Or.inr ⟨ht.1, ?_, ht.2.2⟩
      by_contra hn
      push Not at hn
      have := chain a aS.1 a' a'S.1 t ht.1 a'S.2.1 c.le (by linarith) (by linarith)
      have : t ≤ a' := le_csSup cpt2.bddAbove ⟨ht.1, at', by linarith⟩
      linarith
    have fin : volume (Icc a a' ∪ (C ∩ Icc (a' + G) W)) ≠ ⊤ :=
      measure_union_ne_top measure_Icc_lt_top.ne
        (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
    have m := (measureReal_mono split fin).trans (measureReal_union_le _ _)
    have m1 := small a a' a'S.2.1 len
    have ax : x ≤ a := aS.2.1
    have aW : a ≤ W := aS.2.2
    rcases le_or_gt (a' + G) W with c | c
    · have rec' := ih (a' + G) (by
        push_cast at h; linarith [a'S.2.1]) (by linarith)
      rw [max_eq_left (by linarith : 0 ≤ W - (a' + G))] at rec'
      rw [max_eq_left (by linarith : 0 ≤ W - x)]
      have l0 : 0 ≤ a' - a := by linarith [a'S.2.1]
      have key : volume.real (Icc a a') ≤ d / (d+G) * ((a' - a) + G) := by
        rw [Real.volume_real_Icc_of_le a'S.2.1, div_mul_eq_mul_div, le_div_iff₀ dG0]
        nlinarith
      have : d / (d+G) * ((a' - a) + G) + d / (d+G) * (W - (a' + G)) = d / (d+G) * (W - a) := by
        ring
      have := mul_le_mul_of_nonneg_left (by linarith : W - a ≤ W - x) q0
      linarith
    · have : C ∩ Icc (a' + G) W = ∅ := by
        rw [Icc_eq_empty (not_le.mpr c), inter_empty]
      rw [this, measureReal_empty, add_zero] at m
      linarith

/-- Among `K` closed sets covering the line, one has an interval of length `l < 2 g K/(K-1)` in its
closed `g`-neighbourhood. -/
lemma long_interval {K : ℕ} (K2 : 2 ≤ K) {C : Fin K → Set ℝ} (hC : ∀ j, IsClosed (C j))
    (cover : ∀ t, ∃ j, t ∈ C j) {g l : ℝ} (g0 : 0 < g) (gl : 2 * g < l)
    (hl : l * (K - 1) < 2 * g * K) :
    ∃ j a, ∀ y ∈ Icc a (a + l), ∃ c ∈ C j, |c - y| ≤ g := by
  by_contra hn
  push Not at hn
  have K1 : (1:ℝ) < K := by exact_mod_cast K2
  set d := l - 2 * g with hd
  set G := 2 * g with hG
  have d0 : 0 < d := by rw [hd]; linarith
  have G0 : 0 < G := by positivity
  have dK : d * (K - 1) < G := by rw [hd]; linear_combination hl
  have dG : d < G := by
    have : d * 1 ≤ d * (K - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ d0.le
      have : (2:ℝ) ≤ K := by exact_mod_cast K2
      linarith
    linarith
  have chain : ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, ∀ z ∈ C j, x ≤ y → y ≤ z → y - x ≤ G → z - y ≤ G →
      z - x ≤ d := by
    intro j x hx y hy z hz xy yz h1 h2
    by_contra c
    push Not at c
    obtain ⟨t, ht, far⟩ := hn j (x - g)
    have t2 : t ≤ z + g := by rw [hd] at c; linarith [ht.2]
    rcases le_or_gt t (x + g) with c1 | c1
    · exact absurd (far x hx) (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩))
    rcases le_or_gt t (y + g) with c2 | c2
    · exact absurd (far y hy) (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith [hG]⟩))
    · exact absurd (far z hz) (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith [hG]⟩))
  have dG0 : 0 < d + G := by linarith
  have gap : 0 < 1 - K * (d / (d+G)) := by
    have : K * (d / (d+G)) < 1 := by
      rw [← mul_div_assoc, div_lt_one dG0]; nlinarith
    linarith
  have Kd : 0 ≤ (K:ℝ) * d := by positivity
  set W := (K * d + 1) / (1 - K * (d / (d+G))) with hW
  have W0 : 0 < W := div_pos (by linarith) gap
  have each : ∀ j, volume.real (C j ∩ Icc 0 W) ≤ d / (d+G) * W + d := by
    intro j
    obtain ⟨n, hn'⟩ := exists_nat_ge (W / G)
    rw [div_le_iff₀ G0] at hn'
    have := cluster_measure (W := W) (hC j) d0.le G0 dG (chain j) n 0 (by linarith) (by linarith)
    rwa [sub_zero, max_eq_left W0.le] at this
  have sub : Icc (0:ℝ) W ⊆ ⋃ j, C j ∩ Icc 0 W := fun t ht => by
    obtain ⟨j, hj⟩ := cover t
    exact mem_iUnion.mpr ⟨j, hj, ht⟩
  have fin : volume (⋃ j, C j ∩ Icc 0 W) ≠ ⊤ :=
    measure_ne_top_of_subset (iUnion_subset fun j => inter_subset_right) measure_Icc_lt_top.ne
  have total := (measureReal_mono sub fin).trans (measureReal_iUnion_fintype_le _)
  rw [Real.volume_real_Icc_of_le W0.le, sub_zero] at total
  have := total.trans (Finset.sum_le_sum (fun j _ => each j))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have e : W * (1 - K * (d / (d+G))) = K * d + 1 := by
    rw [hW]; exact div_mul_cancel₀ _ gap.ne'
  nlinarith

/-- For every `l < 2 g K/(K-1)` and `eta > 0` there is `R0` such that no `K`-state latch with admissible laws has
ratio below `1 + l - eps - eta` once the mass range exceeds `R0`. -/
theorem noisy_latch_lower {eps eta g l : ℝ} {K : ℕ} (K2 : 2 ≤ K) (g0 : 0 < g) (l0 : 0 < l)
    (hl : l < 2 * g * K / (K - 1)) (e0 : 0 < eps) (e1 : eps < 1) (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ (q : ℝ → Fin K) (Phi : Fin K → ℝ → ℝ → ℝ) (rho : ℝ),
      (∀ j, Admissible (Phi j)) →
      (∀ m ∈ Icc 1 R, ∀ u0 > 0, ∀ r : ℝ, |r - log u0| ≤ g →
        (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion (Phi (q r)) m u0 X v → Phi (q r) X (v X) ≤ rho * m * u0) ∧
        (∀ v, Motion (Phi (q r)) m u0 1 v → v 1 ≤ eps * u0)) →
      1 + l - eps - eta ≤ rho := by
  have K1 : (1:ℝ) < K := by exact_mod_cast K2
  have Km : (0:ℝ) < K - 1 := by linarith
  have lam1 : exp (-l) < 1 := exp_lt_one_iff.mpr (by linarith)
  obtain ⟨R0, H⟩ := interval_lower_uniform (eta := eta) (exp_pos (-l)) lam1 e0 e1 eta0
  refine ⟨R0, fun R hR q Phi rho adm hs => ?_⟩
  have lw : log (1 / exp (-l)) = l := by rw [one_div, log_inv, log_exp, neg_neg]
  -- some state faces a whole interval of length l
  have key : ∃ j a, ∀ y ∈ Icc a (a + l), ∃ r, q r = j ∧ |r - y| ≤ g := by
    rcases le_or_gt l (2 * g) with c | c
    · refine ⟨q 0, -g, fun y hy => ⟨0, rfl, abs_le.mpr ⟨?_, ?_⟩⟩⟩
      · linarith [hy.2]
      · linarith [hy.1]
    have hl' : l * (K - 1) < 2 * g * K := by
      rwa [lt_div_iff₀ Km] at hl
    have K0 : (0:ℝ) < 2 * K := by linarith
    set g' := (l * (K - 1) / (2 * K) + g) / 2 with hg'
    have lg : l * (K - 1) / (2 * K) < g := by
      rw [div_lt_iff₀ K0]; linarith
    have g1 : g' < g := by rw [hg']; linarith
    have g2 : l * (K - 1) / (2 * K) < g' := by rw [hg']; linarith
    have g0' : 0 < g' := lt_trans (div_pos (mul_pos l0 Km) K0) g2
    have h1 : l * (K - 1) < 2 * g' * K := by
      rw [div_lt_iff₀ K0] at g2; linarith
    obtain ⟨j, a, h⟩ := long_interval K2 (C := fun j => closure (q ⁻¹' {j}))
      (fun _ => isClosed_closure) (fun t => ⟨q t, subset_closure rfl⟩) g0' (by linarith) h1
    refine ⟨j, a, fun y hy => ?_⟩
    obtain ⟨c', hc, hcy⟩ := h y hy
    obtain ⟨r, hr, d⟩ := Metric.mem_closure_iff.mp hc (g - g') (by linarith)
    rw [Real.dist_eq] at d
    refine ⟨r, hr, ?_⟩
    have := abs_sub_le r c' y
    rw [abs_sub_comm r c'] at this; linarith
  obtain ⟨j, a, h⟩ := key
  have sub : Icc (exp (-l) * exp (a + l)) (exp (a + l)) ⊆
      {u0 | 0 < u0 ∧ ∃ r, q r = j ∧ |r - log u0| ≤ g} := by
    intro u hu
    rw [← exp_add, show -l + (a + l) = a by ring] at hu
    have u0' : 0 < u := lt_of_lt_of_le (exp_pos _) hu.1
    refine ⟨u0', h _ ⟨?_, ?_⟩⟩
    · have := log_le_log (exp_pos _) hu.1
      rwa [log_exp] at this
    · have := log_le_log u0' hu.2
      rwa [log_exp] at this
  have := H R hR (exp (a + l)) (exp_pos _) _ sub (Phi j) rho (adm j) (fun m hm u0 hu => by
    obtain ⟨u00, r, hr, d⟩ := hu
    rw [← hr]
    exact hs m hm u0 u00 r d)
  rwa [lw] at this

end ImpactAbsorption
