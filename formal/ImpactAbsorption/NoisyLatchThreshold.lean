import ImpactAbsorption.PeriodicImprovement
import ImpactAbsorption.NoisyLatchLowerBound

/-!
# When a noisy stored state helps
-/

namespace ImpactAbsorption

open Real Set ImpactGeneral

/-- If `2 g K/(K-1) < log R`, some `K`-state latch has ratio strictly below the memoryless optimum. -/
theorem latch_helps {R eps g : ℝ} {K : ℕ} (K2 : 2 ≤ K) (g0 : 0 ≤ g) (R1 : 1 < R) (e0 : 0 < eps)
    (e1 : eps ≤ exp (-1)) (small : 2 * g * K / (K - 1) < log R) :
    ∃ rho < 1 + log R / exp 1 - eps, ∃ (q : ℝ → Fin K) (Phi : Fin K → ℝ → ℝ → ℝ),
      (∀ j, Admissible (Phi j)) ∧ ∀ m ∈ Icc 1 R, ∀ u0 > 0, ∀ r : ℝ, |r - log u0| ≤ g →
        (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion (Phi (q r)) m u0 X v →
          Phi (q r) X (v X) ≤ rho * m * u0) ∧
        (∀ v, Motion (Phi (q r)) m u0 1 v → v 1 ≤ eps * u0) ∧
        ∃ v, Motion (Phi (q r)) m u0 1 v := by
  have K1 : (1:ℝ) < K := by exact_mod_cast K2
  have Km : (0:ℝ) < K - 1 := by linarith
  have K0 : 0 < K := by omega
  have KZ : (0:ℤ) < K := by exact_mod_cast K0
  have lR : 0 < log R := log_pos R1
  have small' : 2 * g / (K - 1) < log R - 2 * g := by
    have : 2 * g * K / (K - 1) = 2 * g / (K - 1) + 2 * g := by field_simp; ring
    linarith
  set c := (2 * g / (K - 1) + (log R - 2 * g)) / 2 with hc
  have q0 : 0 ≤ 2 * g / (K - 1) := div_nonneg (by linarith) Km.le
  have c1 : 2 * g / (K - 1) < c := by rw [hc]; linarith
  have c2 : c < log R - 2 * g := by rw [hc]; linarith
  have c0 : 0 < c := lt_of_le_of_lt q0 c1
  have gap : 0 < (K - 1) * c - 2 * g := by
    rw [div_lt_iff₀ Km] at c1; linarith
  set P := exp (K * c) with hP
  have P1 : 1 < P := one_lt_exp_iff.mpr (by positivity)
  have Pz : ∀ k : ℤ, P ^ k = exp (k * (K * c)) := fun k => by
    rw [hP, ← rpow_intCast, ← exp_mul, mul_comm]
  set A : Fin K → Set ℝ := fun j => exp '' Icc ((j:ℕ) * c - c - g) ((j:ℕ) * c + g) with hA
  have each : ∀ j : Fin K, ∃ rho < I (Icc 1 R) R eps, ∃ Phi, Admissible Phi ∧
      HasRatioA (Icc 1 R) (fun _ => per P (A j)) eps Phi rho ∧
      (∀ m ∈ Icc 1 R, ∀ u0 ∈ per P (A j), ∃ v, Motion Phi m u0 1 v) := by
    intro j
    refine strict_improvement_periodic R1 P1 (isCompact_Icc.image continuous_exp) ?_ e0 e1 ?_
    · rintro _ ⟨y, _, rfl⟩; exact exp_pos y
    rintro _ ⟨y0, hy0, rfl⟩ sub
    set t := min (((K - 1) * c - 2 * g) / 2) (log R - (c + 2 * g)) with ht
    have t0 : 0 < t := lt_min (by linarith) (by linarith)
    have t1 : t ≤ ((K - 1) * c - 2 * g) / 2 := min_le_left _ _
    have t2 : t ≤ log R - (c + 2 * g) := min_le_right _ _
    set y1 := (j:ℕ) * c + g + t with hy1
    have mem : exp y1 ∈ Icc (exp y0) (R * exp y0) := by
      refine ⟨exp_le_exp.mpr (by linarith [hy0.2]), ?_⟩
      rw [← exp_log (by linarith : (0:ℝ) < R), ← exp_add]
      exact exp_le_exp.mpr (by linarith [hy0.1])
    obtain ⟨k, _, ⟨y, hy, rfl⟩, e⟩ := sub mem
    rw [Pz, ← exp_add] at e
    have e' := exp_injective e
    have Kc : 0 ≤ (K:ℝ) * c := by positivity
    rcases le_or_gt k 0 with h | h
    · have : (k:ℝ) ≤ 0 := by exact_mod_cast h
      have := mul_nonpos_of_nonpos_of_nonneg this Kc
      linarith [hy.2]
    · have : (1:ℝ) ≤ k := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this Kc
      linarith [hy.1]
  choose rj hrj Phi adm hr hm using each
  haveI : Nonempty (Fin K) := ⟨⟨0, K0⟩⟩
  obtain ⟨jm, _, jmax⟩ := Finset.univ.exists_max_image rj Finset.univ_nonempty
  set q : ℝ → Fin K := fun y => ⟨(⌈y / c⌉ % (K:ℤ)).toNat, by
    have a := Int.emod_nonneg ⌈y / c⌉ KZ.ne'
    have b := Int.emod_lt_of_pos ⌈y / c⌉ KZ
    omega⟩ with hq
  refine ⟨rj jm, ?_, q, Phi, adm, fun m hmm u0 u00 r hrd => ?_⟩
  · rw [← I_Icc R1.le e0 e1]; exact hrj jm
  set n := ⌈r / c⌉ with hn
  have jq : (((q r : ℕ)) : ℤ) = n % K := by
    show (((n % (K:ℤ)).toNat : ℕ) : ℤ) = n % K
    have := Int.emod_nonneg n KZ.ne'
    omega
  have hi : r ≤ n * c := by
    have := Int.le_ceil (r / c)
    rwa [div_le_iff₀ c0] at this
  have lo : n * c - c < r := by
    have := Int.ceil_lt_add_one (r / c)
    rw [← hn] at this
    have : (n:ℝ) - 1 < r / c := by linarith
    rw [lt_div_iff₀ c0] at this; nlinarith
  obtain ⟨y1, y2⟩ := abs_le.mp hrd
  have mem : u0 ∈ per P (A (q r)) := by
    set k := n / (K:ℤ) with hk
    have nk : (n:ℝ) = K * (k:ℝ) + ((q r : ℕ) : ℝ) := by
      have h : (K:ℤ) * (n / K) + n % K = n := Int.mul_ediv_add_emod n K
      rw [← jq, ← hk] at h
      exact_mod_cast h.symm
    refine ⟨k, exp (log u0 - k * (K * c)), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have : (n:ℝ) * c = k * (K * c) + ((q r : ℕ) : ℝ) * c := by rw [nk]; ring
      linarith
    · have : (n:ℝ) * c = k * (K * c) + ((q r : ℕ) : ℝ) * c := by rw [nk]; ring
      linarith
    · rw [Pz, ← exp_add, add_sub_cancel, exp_log u00]
  have mono : rj (q r) * m * u0 ≤ rj jm * m * u0 := by
    have m0 : 0 ≤ m := le_trans zero_le_one hmm.1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (jmax _ (Finset.mem_univ _)) m0) u00.le
  exact ⟨fun X hX v mv => ((hr (q r)).limit m hmm u0 mem X hX v mv).trans mono,
    fun v mv => (hr (q r)).stop m hmm u0 mem v mv, hm (q r) m hmm u0 mem⟩

/-- If `log R < 2 g K/(K-1)`, no `K`-state latch beats the memoryless optimum. -/
theorem latch_useless {R eps g rho : ℝ} {K : ℕ} (K2 : 2 ≤ K) (g0 : 0 < g) (R1 : 1 < R)
    (e0 : 0 < eps) (e1 : eps ≤ exp (-1)) (big : log R < 2 * g * K / (K - 1))
    (q : ℝ → Fin K) (Phi : Fin K → ℝ → ℝ → ℝ) (adm : ∀ j, Admissible (Phi j))
    (hs : ∀ m ∈ Icc 1 R, ∀ u0 > 0, ∀ r : ℝ, |r - log u0| ≤ g →
      (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion (Phi (q r)) m u0 X v → Phi (q r) X (v X) ≤ rho * m * u0) ∧
      (∀ v, Motion (Phi (q r)) m u0 1 v → v 1 ≤ eps * u0)) :
    1 + log R / exp 1 - eps ≤ rho := by
  have K1 : (1:ℝ) < K := by exact_mod_cast K2
  have Km : (0:ℝ) < K - 1 := by linarith
  have e1' : eps < 1 := lt_of_le_of_lt e1 (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  have lR : 0 < log R := log_pos R1
  have key : ∃ j a, ∀ y ∈ Icc a (a + log R), ∃ r, q r = j ∧ |r - y| ≤ g := by
    rcases le_or_gt (log R) (2 * g) with c | c
    · refine ⟨q 0, -g, fun y hy => ⟨0, rfl, abs_le.mpr ⟨?_, ?_⟩⟩⟩
      · linarith [hy.2]
      · linarith [hy.1]
    have hl' : log R * (K - 1) < 2 * g * K := by rwa [lt_div_iff₀ Km] at big
    have K0 : (0:ℝ) < 2 * K := by linarith
    set g' := (log R * (K - 1) / (2 * K) + g) / 2 with hg'
    have lg : log R * (K - 1) / (2 * K) < g := by rw [div_lt_iff₀ K0]; linarith
    have g1 : g' < g := by rw [hg']; linarith
    have g2 : log R * (K - 1) / (2 * K) < g' := by rw [hg']; linarith
    have g0' : 0 < g' := lt_trans (div_pos (mul_pos lR Km) K0) g2
    have h1 : log R * (K - 1) < 2 * g' * K := by rw [div_lt_iff₀ K0] at g2; linarith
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
  set A : Set ℝ := {u0 | 0 < u0 ∧ ∃ r, q r = j ∧ |r - log u0| ≤ g} with hA
  rw [← I_Icc R1.le e0 e1]
  refine lower_bound_general (A := fun _ => A) (a := exp a) (masses_Icc R1.le) (exp_pos _)
    (fun m hm u hu => ?_) e0 e1' (adm j) ⟨fun m hm u0 hu X hX v mv => ?_, fun m hm u0 hu v mv => ?_⟩
  · have u0' : 0 < u := lt_of_lt_of_le (exp_pos _) hu.1
    have up : u ≤ R * exp a := hu.2.trans
      (div_le_self (mul_nonneg (by linarith) (exp_pos _).le) hm.1)
    refine ⟨u0', h _ ⟨?_, ?_⟩⟩
    · have := log_le_log (exp_pos _) hu.1
      rwa [log_exp] at this
    · have := log_le_log u0' up
      rw [log_mul (by linarith : R ≠ 0) (exp_pos _).ne', log_exp] at this
      linarith
  · obtain ⟨u00, r, hr, d⟩ := hu
    subst hr
    exact (hs m hm u0 u00 r d).1 X hX v mv
  · obtain ⟨u00, r, hr, d⟩ := hu
    subst hr
    exact (hs m hm u0 u00 r d).2 v mv

end ImpactAbsorption
