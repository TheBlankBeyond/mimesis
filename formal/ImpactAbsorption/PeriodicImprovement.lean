import ImpactAbsorption.StrictImprovement

/-!
# Strict improvement for scale-periodic speed sets

`per P A0` is the set of all `P^k a` with `a` in the compact set `A0`. The envelope of `StrictImprovement` is made
scale-periodic by taking the infimum over all rescalings.
-/

namespace ImpactGeneral

open Real Set Filter Topology

def per (P : ℝ) (A0 : Set ℝ) : Set ℝ := {u | ∃ k : ℤ, ∃ a ∈ A0, u = P ^ k * a}

section Periodic

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
variable {mm uu : C(K, ℝ)} {L P : ℝ}

variable (mm uu L P) in
noncomputable def term (U : C(K, ℝ)) (w : ℝ) (k : ℤ) : ℝ := P ^ k * H mm uu L U (w / P ^ k)

variable (mm uu L P) in
/-- Envelope over the rescalings with `k <= N0`. -/
noncomputable def Hn (N0 : ℤ) (U : C(K, ℝ)) (w : ℝ) : ℝ := ⨅ k : {k : ℤ // k ≤ N0}, term mm uu L P U w k

variable (mm uu L P) in
/-- Envelope over all rescalings. -/
noncomputable def Hinf (U : C(K, ℝ)) (w : ℝ) : ℝ := ⨅ k : ℤ, term mm uu L P U w k

variable (hm : ∀ q, 0 ≤ mm q) (hu : ∀ q, 0 ≤ uu q) (L0 : 0 ≤ L) (P1 : 1 < P)
include hm hu L0 P1

lemma term_nonneg (U : C(K, ℝ)) (w : ℝ) (k : ℤ) : 0 ≤ term mm uu L P U w k :=
  mul_nonneg (zpow_nonneg (by linarith) _) (H_nonneg hm hu L0 _ _)

lemma term_bdd {ι : Type*} (f : ι → ℤ) (U : C(K, ℝ)) (w : ℝ) :
    BddBelow (range (fun i => term mm uu L P U w (f i))) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact term_nonneg hm hu L0 P1 _ _ _⟩

lemma term_le (U V : C(K, ℝ)) (w z : ℝ) (k : ℤ) :
    term mm uu L P U w k ≤ term mm uu L P V z k + L * (|w - z| + P ^ k * dist U V) := by
  have pk : (0:ℝ) < P ^ k := zpow_pos (by linarith) _
  have := mul_le_mul_of_nonneg_left (H_le hm hu L0 U V (w / P^k) (z / P^k)) pk.le
  refine this.trans_eq ?_
  unfold term
  rw [← sub_div, abs_div, abs_of_pos pk]
  field_simp

lemma Hn_le (N0 : ℤ) (U V : C(K, ℝ)) (w z : ℝ) :
    Hn mm uu L P N0 U w ≤ Hn mm uu L P N0 V z + L * (|w - z| + P ^ N0 * dist U V) := by
  haveI : Nonempty {k : ℤ // k ≤ N0} := ⟨⟨N0, le_rfl⟩⟩
  have : Hn mm uu L P N0 U w - L * (|w - z| + P ^ N0 * dist U V) ≤ Hn mm uu L P N0 V z := by
    refine le_ciInf fun k => ?_
    have a : Hn mm uu L P N0 U w ≤ term mm uu L P U w k :=
      ciInf_le (term_bdd hm hu L0 P1 Subtype.val U w) k
    have b := term_le hm hu L0 P1 U V w z k
    have c : P ^ (k:ℤ) * dist U V ≤ P ^ N0 * dist U V :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ P1.le k.2) dist_nonneg
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl |w - z|) c) L0
    linarith
  linarith

lemma Hn_dist (N0 : ℤ) (U V : C(K, ℝ)) (w z : ℝ) :
    |Hn mm uu L P N0 U w - Hn mm uu L P N0 V z| ≤ L * (|w - z| + P ^ N0 * dist U V) := by
  have a := Hn_le hm hu L0 P1 N0 U V w z
  have b := Hn_le hm hu L0 P1 N0 V U z w
  rw [abs_sub_comm z w, dist_comm] at b
  rw [abs_le]; constructor <;> linarith

lemma Hn_cont (N0 : ℤ) : Continuous (fun z : C(K, ℝ) × ℝ => Hn mm uu L P N0 z.1 z.2) := by
  have pN : (0:ℝ) < P ^ N0 := zpow_pos (by linarith) _
  refine (LipschitzWith.of_dist_le_mul (K := (L * (1 + P ^ N0)).toNNReal) (fun a b => ?_)).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg L0 (by linarith))]
  refine (Hn_dist hm hu L0 P1 N0 _ _ _ _).trans ?_
  have h1 : |a.2 - b.2| ≤ dist a b := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ L0
  have := mul_le_mul_of_nonneg_left h2 pN.le
  linarith

lemma Hn_nonneg (N0 : ℤ) (U : C(K, ℝ)) (w : ℝ) : 0 ≤ Hn mm uu L P N0 U w := by
  haveI : Nonempty {k : ℤ // k ≤ N0} := ⟨⟨N0, le_rfl⟩⟩
  exact le_ciInf fun k => term_nonneg hm hu L0 P1 _ _ _

lemma Hn_le_H {N0 : ℤ} (N00 : 0 ≤ N0) (U : C(K, ℝ)) (w : ℝ) : Hn mm uu L P N0 U w ≤ H mm uu L U w := by
  refine (ciInf_le (term_bdd hm hu L0 P1 Subtype.val U w) ⟨0, N00⟩).trans_eq ?_
  simp [term]

lemma Hn_body {N0 : ℤ} (N00 : 0 ≤ N0) (U : C(K, ℝ)) (p : K) :
    Hn mm uu L P N0 U (U p) ≤ mm p * uu p :=
  (Hn_le_H hm hu L0 P1 N00 U _).trans (H_body hm hu L0 U p)

lemma le_Hn (N0 : ℤ) {U : C(K, ℝ)} {w g : ℝ} (w0 : 0 ≤ w) (g0 : 0 ≤ g) (gL : g ≤ L)
    (h : ∀ q, U q * g ≤ mm q * uu q) : w * g ≤ Hn mm uu L P N0 U w := by
  haveI : Nonempty {k : ℤ // k ≤ N0} := ⟨⟨N0, le_rfl⟩⟩
  refine le_ciInf fun k => ?_
  have pk : (0:ℝ) < P ^ (k:ℤ) := zpow_pos (by linarith) _
  have := mul_le_mul_of_nonneg_left
    (le_H (mm := mm) (uu := uu) L0 (div_nonneg w0 pk.le) g0 gL h) pk.le
  refine le_trans (le_of_eq ?_) this
  field_simp

/-- Large rescalings never bind for bounded speeds, so the full envelope is a truncated one. -/
lemma Hinf_eq_Hn {N0 : ℤ} (N00 : 0 ≤ N0) {amin W w : ℝ} (ha : ∀ q, amin ≤ mm q * uu q)
    (hN : L * W ≤ P ^ N0 * amin) (amin0 : 0 ≤ amin) {U : C(K, ℝ)} (U0 : ∀ q, 0 ≤ U q)
    (w0 : 0 ≤ w) (wW : w ≤ W) : Hinf mm uu L P U w = Hn mm uu L P N0 U w := by
  haveI : Nonempty {k : ℤ // k ≤ N0} := ⟨⟨N0, le_rfl⟩⟩
  refine le_antisymm (le_ciInf fun k => ciInf_le (term_bdd hm hu L0 P1 id U w) k.1)
    (le_ciInf fun k => ?_)
  rcases le_or_gt k N0 with h | h
  · exact ciInf_le (term_bdd hm hu L0 P1 Subtype.val U w) ⟨k, h⟩
  have pk : (0:ℝ) < P ^ k := zpow_pos (by linarith) _
  have big : L * W ≤ P ^ k * amin :=
    hN.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ P1.le h.le) amin0)
  have small : L * (w / P ^ k) ≤ amin := by
    rw [← mul_div_assoc, div_le_iff₀ pk, mul_comm amin]
    exact (mul_le_mul_of_nonneg_left wW L0).trans big
  have low : L * (w / P ^ k) ≤ H mm uu L U (w / P ^ k) := by
    have z0 : 0 ≤ w / P ^ k := div_nonneg w0 pk.le
    refine le_min (by rw [max_eq_left z0]) (le_ciInf fun q => ?_)
    have := mul_nonneg L0 (abs_nonneg (w / P ^ k - U q))
    have := ha q
    linarith
  have t : L * w ≤ term mm uu L P U w k := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low pk.le)
    field_simp
  refine le_trans ?_ t
  refine (Hn_le_H hm hu L0 P1 N00 U w).trans ?_
  unfold H
  exact (min_le_left _ _).trans_eq (by rw [max_eq_left w0])

lemma Hinf_nonneg (U : C(K, ℝ)) (w : ℝ) : 0 ≤ Hinf mm uu L P U w :=
  le_ciInf fun k => term_nonneg hm hu L0 P1 _ _ _

lemma Hinf_lip (U : C(K, ℝ)) (w z : ℝ) :
    |Hinf mm uu L P U w - Hinf mm uu L P U z| ≤ L * |w - z| := by
  have key : ∀ w z, Hinf mm uu L P U w - L * |w - z| ≤ Hinf mm uu L P U z := by
    intro w z
    refine le_ciInf fun k => ?_
    have a : Hinf mm uu L P U w ≤ term mm uu L P U w k := ciInf_le (term_bdd hm hu L0 P1 id U w) k
    have b := term_le hm hu L0 P1 U U w z k
    rw [dist_self, mul_zero, add_zero] at b
    linarith
  have a := key w z
  have b := key z w
  rw [abs_sub_comm z w] at b
  rw [abs_le]; constructor <;> linarith

omit hm hu L0 in
lemma Hinf_scale (U : C(K, ℝ)) (w : ℝ) (j : ℤ) :
    Hinf mm uu L P U (P ^ j * w) = P ^ j * Hinf mm uu L P U w := by
  have P0 : P ≠ 0 := by linarith
  have pj : (0:ℝ) < P ^ j := zpow_pos (by linarith) _
  unfold Hinf
  rw [Real.mul_iInf_of_nonneg pj.le, ← (Equiv.addRight j).iInf_comp]
  refine iInf_congr (fun k => ?_)
  show term mm uu L P U (P ^ j * w) (k + j) = _
  unfold term
  rw [zpow_add₀ P0, mul_comm (P^k), mul_assoc, mul_div_mul_left _ _ pj.ne']

/-- The truncated envelope attains its value whenever it is strictly below `L w`. -/
lemma Hn_attain {N0 : ℤ} {U : C(K, ℝ)} {w g : ℝ} (w0 : 0 < w) (gL : g < L)
    (e : Hn mm uu L P N0 U w = w * g) : ∃ k ≤ N0, term mm uu L P U w k = w * g := by
  haveI : Nonempty {k : ℤ // k ≤ N0} := ⟨⟨N0, le_rfl⟩⟩
  have P0 : (0:ℝ) < P := by linarith
  set M := ‖U‖ with hM
  have M0 : 0 ≤ M := norm_nonneg _
  have gap : 0 < w * (L - g) / 2 := by
    have := mul_pos w0 (sub_pos.mpr gL); linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < w * (L - g) / 2 / (L * (M + 1) + 1) from
      div_pos gap (by have := mul_nonneg L0 (add_nonneg M0 zero_le_one); linarith))
    (inv_lt_one_of_one_lt₀ P1)
  have far : ∀ k : ℤ, k < -(n:ℤ) → w * g + w * (L - g) / 2 ≤ term mm uu L P U w k := by
    intro k hk
    have pk : (0:ℝ) < P ^ k := zpow_pos P0 _
    have small : P ^ k * (L * (M + 1) + 1) ≤ w * (L - g) / 2 := by
      have h1 : P ^ k ≤ (P⁻¹) ^ n := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        exact zpow_le_zpow_right₀ P1.le hk.le
      have d : 0 < L * (M + 1) + 1 := by
        have := mul_nonneg L0 (add_nonneg M0 zero_le_one); linarith
      rw [lt_div_iff₀ d] at hn
      exact (mul_le_mul_of_nonneg_right h1 d.le).trans hn.le
    have low : L * (w / P ^ k) - L * M ≤ H mm uu L U (w / P ^ k) := by
      have z0 : 0 ≤ w / P ^ k := div_nonneg w0.le pk.le
      have LM := mul_nonneg L0 M0
      refine le_min (by rw [max_eq_left z0]; linarith) (le_ciInf fun q => ?_)
      have a : U q ≤ M := (le_abs_self _).trans (U.norm_coe_le_norm q)
      have b : w / P ^ k - M ≤ |w / P ^ k - U q| :=
        le_trans (by linarith) (le_abs_self _)
      have := mul_le_mul_of_nonneg_left b L0
      have := mul_nonneg (hm q) (hu q)
      linarith
    have := mul_le_mul_of_nonneg_left low pk.le
    have e2 : P ^ k * (L * (w / P ^ k) - L * M) = L * w - P ^ k * (L * M) := by field_simp
    rw [e2] at this
    unfold term
    have : P ^ k * (L * M) ≤ P ^ k * (L * (M + 1) + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) pk.le
    nlinarith
  set S := (Finset.Icc (-(n:ℤ)) N0) ∪ {N0} with hS
  have Sne : S.Nonempty := ⟨N0, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  have Sle : ∀ k ∈ S, k ≤ N0 := by
    intro k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (Finset.mem_Icc.mp h).2
    · exact (Finset.mem_singleton.mp h).le
  obtain ⟨k0, hk0, kmin⟩ := S.exists_min_image (term mm uu L P U w) Sne
  refine ⟨k0, Sle k0 hk0, le_antisymm ?_ ?_⟩
  · by_contra hc
    push Not at hc
    have : min (term mm uu L P U w k0) (w * g + w * (L - g) / 2) ≤ Hn mm uu L P N0 U w := by
      refine le_ciInf fun k => ?_
      rcases lt_or_ge (k:ℤ) (-(n:ℤ)) with h | h
      · exact (min_le_right _ _).trans (far _ h)
      · exact (min_le_left _ _).trans (kmin _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h, k.2⟩)))
    rw [e] at this
    exact absurd this (not_le.mpr (lt_min hc (by linarith)))
  · rw [← e]
    exact ciInf_le (term_bdd hm hu L0 P1 Subtype.val U w) ⟨k0, Sle k0 hk0⟩

end Periodic

attribute [local irreducible] H in
set_option maxHeartbeats 1000000 in
/-- Strict improvement for a scale-periodic speed set. -/
theorem strict_improvement_periodic {R eps P : ℝ} {A : Set ℝ} (R1 : 1 < R) (P1 : 1 < P) (Ac : IsCompact A)
    (Apos : A ⊆ Ioi 0) (e0 : 0 < eps) (e1 : eps ≤ exp (-1))
    (gap : ∀ a ∈ A, ¬ Icc a (R * a) ⊆ per P A) :
    ∃ rho < I (Icc 1 R) R eps, ∃ Phi, Admissible Phi ∧
      HasRatioA (Icc 1 R) (fun _ => per P A) eps Phi rho ∧
      (∀ m ∈ Icc 1 R, ∀ u0 ∈ per P A, ∃ v, Motion Phi m u0 1 v) := by
  have R0 : 0 < R := by linarith
  have hM : Masses (Icc 1 R) R := masses_Icc R1.le
  have e1' : eps < 1 := lt_of_le_of_lt e1 (by rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num))
  set N := R * log (1 / eps) with hN
  have L1 : 1 ≤ log (1 / eps) := by
    have := log_le_log e0 e1
    rw [log_exp] at this
    rw [one_div, log_inv]; linarith
  have RN : R ≤ N := le_mul_of_one_le_right R0.le L1
  have N0 : 0 < N := lt_of_lt_of_le R0 RN
  have mono : StrictMono (Θ (Icc 1 R)) :=
    strictMono_of_deriv_pos (fun t => by rw [(Θ_deriv hM t).deriv]; exact inv_pos.mpr (G_pos hM t))
  have h0 : Θ (Icc 1 R) 0 = 0 := by simp [Θ]
  set J := Θ (Icc 1 R) N with hJ
  have J0 : 0 < J := h0 ▸ mono N0
  show ∃ rho < J, _
  rcases A.eq_empty_or_nonempty with hA | hAne
  · refine ⟨J - 1, by linarith, fun _ _ => 0, ⟨continuousOn_const, fun _ _ _ _ => le_rfl,
      fun _ _ _ => ⟨0, fun _ _ => (LipschitzWith.const 0).lipschitzOnWith⟩⟩, ⟨?_, ?_⟩, ?_⟩
    · intro m _ u0 ⟨_, a, ha, _⟩; simp [hA] at ha
    · intro m _ u0 ⟨_, a, ha, _⟩; simp [hA] at ha
    · intro m _ u0 ⟨_, a, ha, _⟩; simp [hA] at ha
  -- the orifice clock
  obtain ⟨tau, tau0, ht⟩ := exists_tau hM J0 (by linarith : (0:ℝ) ≤ N + 1) (mono (by linarith))
  have tc : ContinuousOn tau (Icc 0 1) := fun x hx => (ht x hx).1.continuousAt.continuousWithinAt
  have tau1 : tau 1 = N := by
    have d : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun x => Θ (Icc 1 R) (tau x) - J * x) 0 x := by
      intro x hx
      have := ((Θ_deriv hM (tau x)).comp x (ht x hx).1).sub ((hasDerivAt_id x).const_mul J)
      refine this.congr_deriv ?_
      have := (G_pos hM (tau x)).ne'
      field_simp
      ring
    have := constant_of_has_deriv_right_zero (f := fun x => Θ (Icc 1 R) (tau x) - J * x) (a := 0)
      (b := 1) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
    simp only [tau0, h0, mul_one, mul_zero, sub_zero] at this
    exact mono.injective (by linarith)
  have tmono : MonotoneOn tau (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) tc
      (f' := fun x => J * G (Icc 1 R) (tau x))
      (fun x hx => (ht x (interior_subset hx)).1.hasDerivWithinAt) (fun x _ => ?_)
    exact mul_nonneg J0.le (G_pos hM _).le
  -- the bodies
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp Ac
  haveI : Nonempty A := hAne.to_subtype
  haveI : Nonempty (Icc (1:ℝ) R) := ⟨⟨1, le_rfl, R1.le⟩⟩
  let K := Icc (1:ℝ) R × A
  let mm : C(K, ℝ) := ⟨fun q => (q.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  let uu : C(K, ℝ) := ⟨fun q => (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  have m1 : ∀ q : K, 1 ≤ mm q := fun q => q.1.2.1
  have mR : ∀ q : K, mm q ≤ R := fun q => q.1.2.2
  have m0 : ∀ q : K, 0 < mm q := fun q => lt_of_lt_of_le one_pos (m1 q)
  have mnn : ∀ q : K, 0 ≤ mm q := fun q => (m0 q).le
  have u00 : ∀ q : K, 0 < uu q := fun q => Apos q.2.2
  have unn : ∀ q : K, 0 ≤ uu q := fun q => (u00 q).le
  obtain ⟨Bu, hBu⟩ := Ac.bddAbove
  set B := R * Bu with hB
  have mub : ∀ q : K, mm q * uu q ≤ B := fun q =>
    mul_le_mul (mR q) (hBu q.2.2) (unn q) R0.le
  have B0 : 0 ≤ B := by
    obtain ⟨q⟩ : Nonempty K := inferInstance
    exact (mul_nonneg (mnn q) (unn q)).trans (mub q)
  set Gb := R * exp (N / R) with hGb
  have Gb0 : 0 < Gb := mul_pos R0 (exp_pos _)
  set L := 2 * Gb with hL
  have L0 : 0 < L := by positivity
  have P0 : (0:ℝ) < P := by linarith
  obtain ⟨amin, haA, hamin⟩ := Ac.exists_isLeast hAne
  have amin0 : 0 < amin := Apos haA
  have ha : ∀ q : K, amin ≤ mm q * uu q := fun q =>
    (hamin q.2.2).trans (le_mul_of_one_le_left (unn q) (m1 q))
  have Bu0 : 0 < Bu := lt_of_lt_of_le amin0 (hBu haA)
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (L * Bu / amin) P1
  set N0 : ℤ := (n0:ℤ) with hN0d
  have N00 : 0 ≤ N0 := Int.natCast_nonneg _
  have hN0 : L * Bu ≤ P ^ N0 * amin := by
    rw [div_lt_iff₀ amin0] at hn0
    rw [hN0d, zpow_natCast]; exact hn0.le
  set Q := P ^ N0 with hQ
  have Q0 : 0 < Q := zpow_pos P0 _
  -- the vector field
  have Fc : ∀ (r : ℝ) (U : C(K, ℝ)), Continuous (fun p => -(r / mm p) * Hn mm uu L P N0 U (U p)) := by
    intro r U
    have h1 : Continuous (fun p : K => -(r / mm p)) :=
      (continuous_const.div mm.continuous (fun p => (m0 p).ne')).neg
    have h2 : Continuous (fun p : K => Hn mm uu L P N0 U (U p)) :=
      Continuous.comp (g := fun z : C(K, ℝ) × ℝ => Hn mm uu L P N0 z.1 z.2) (f := fun p : K => (U, U p))
        (Hn_cont mnn unn L0.le P1 N0) (continuous_const.prodMk U.continuous)
    exact h1.mul h2
  let F : ℝ → C(K, ℝ) → C(K, ℝ) := fun r U => ⟨fun p => -(r / mm p) * Hn mm uu L P N0 U (U p), Fc r U⟩
  have Fap : ∀ r U p, F r U p = -(r / mm p) * Hn mm uu L P N0 U (U p) := fun _ _ _ => rfl
  have rm : ∀ r : ℝ, 0 ≤ r → ∀ p : K, |-(r / mm p)| ≤ r := by
    intro r r0 p
    rw [abs_neg, abs_of_nonneg (div_nonneg r0 (mnn p))]
    exact div_le_self r0 (m1 p)
  have Flip : ∀ r : ℝ, 0 ≤ r → LipschitzWith (r * L * (1 + Q)).toNNReal (F r) := by
    intro r r0
    refine LipschitzWith.of_dist_le_mul (fun U V => ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (ContinuousMap.dist_le (by positivity)).mpr (fun p => ?_)
    rw [Real.dist_eq, Fap, Fap, ← mul_sub, abs_mul]
    have a := Hn_dist mnn unn L0.le P1 N0 U V (U p) (V p)
    have b : |U p - V p| ≤ dist U V := by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist p
    have c : |Hn mm uu L P N0 U (U p) - Hn mm uu L P N0 V (V p)| ≤ L * ((1 + Q) * dist U V) :=
      a.trans (mul_le_mul_of_nonneg_left (by rw [← hQ]; linarith) L0.le)
    refine (mul_le_mul (rm r r0 p) c (abs_nonneg _) r0).trans (le_of_eq (by ring))
  have Hb : ∀ (U : C(K, ℝ)) (p : K), |Hn mm uu L P N0 U (U p)| ≤ B := by
    intro U p
    rw [abs_of_nonneg (Hn_nonneg mnn unn L0.le P1 _ _ _)]
    exact (Hn_body mnn unn L0.le P1 N00 U p).trans (mub p)
  have Fb : ∀ r : ℝ, 0 ≤ r → ∀ U, ‖F r U‖ ≤ r * B := by
    intro r r0 U
    refine (ContinuousMap.norm_le _ (mul_nonneg r0 B0)).mpr (fun p => ?_)
    rw [Real.norm_eq_abs, Fap, abs_mul]
    exact mul_le_mul (rm r r0 p) (Hb U p) (abs_nonneg _) r0
  have sol : ∀ r : ℝ, 0 ≤ r → ∃ U : ℝ → C(K, ℝ), U 0 = uu ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt U (F r (U t)) (Icc 0 1) t := by
    intro r r0
    have hpl : IsPicardLindelof (fun _ => F r) (tmin := 0) (tmax := 1)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ uu (r * B).toNNReal 0 (r * B).toNNReal
        (r * L * (1 + Q)).toNNReal := by
      refine ⟨fun _ _ => (Flip r r0).lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ x _ => ?_, ?_⟩
      · rw [Real.coe_toNNReal _ (mul_nonneg r0 B0)]; exact Fb r r0 x
      · simp
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- evaluation at a body
  have ev : ∀ (r : ℝ) (U : ℝ → C(K, ℝ)),
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt U (F r (U t)) (Icc 0 1) t) → ∀ p : K, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => U s p) (-(r / mm p) * Hn mm uu L P N0 (U t) (U t p)) (Icc 0 1) t := by
    intro r U hU p t htt
    exact (ContinuousMap.evalCLM ℝ p).hasFDerivAt.comp_hasDerivWithinAt t (hU t htt)
  have pos : ∀ (r : ℝ), 0 ≤ r → ∀ U : ℝ → C(K, ℝ), U 0 = uu →
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt U (F r (U t)) (Icc 0 1) t) →
      ∀ p : K, ∀ x ∈ Icc (0:ℝ) 1, 0 < U x p := by
    intro r r0 U U0 hU p x hx
    by_contra hn
    push Not at hn
    have vc : ContinuousOn (fun s => U s p) (Icc 0 1) :=
      fun s hs => (ev r U hU p s hs).continuousWithinAt
    set Z := Icc (0:ℝ) 1 ∩ (fun s => U s p) ⁻¹' Iic 0 with hZ
    have Zc : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset (vc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨s, hs, smin⟩ := Zc.exists_isLeast ⟨x, hx, hn⟩
    have before : ∀ y ∈ Ico 0 s, 0 < U y p := by
      intro y hy
      by_contra hc
      push Not at hc
      exact absurd (smin ⟨⟨hy.1, hy.2.le.trans hs.1.2⟩, hc⟩) (not_le.mpr hy.2)
    have sub : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hs.1.2
    have gm : MonotoneOn (fun y => U y p * exp (r * L * y)) (Icc 0 s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((vc.mono sub).mul (by fun_prop))
        (f' := fun y => -(r / mm p) * Hn mm uu L P N0 (U y) (U y p) * exp (r * L * y)
          + U y p * (exp (r * L * y) * (r * L))) (fun y hy => ?_) (fun y hy => ?_)
      · have d1 := (ev r U hU p y (sub (interior_subset hy))).mono (interior_subset.trans sub)
        have d2 : HasDerivAt (fun y => exp (r * L * y)) (exp (r * L * y) * (r * L)) y := by
          simpa using ((hasDerivAt_id y).const_mul (r * L)).exp
        exact d1.mul d2.hasDerivWithinAt
      · rw [interior_Icc] at hy
        have w0 := before y ⟨hy.1.le, hy.2⟩
        have h1 : Hn mm uu L P N0 (U y) (U y p) ≤ L * U y p := by
          refine (Hn_le_H mnn unn L0.le P1 N00 _ _).trans ?_
          unfold H
          refine (min_le_left _ _).trans_eq ?_
          rw [max_eq_left w0.le]
        have h2 : r / mm p * Hn mm uu L P N0 (U y) (U y p) ≤ r * (L * U y p) :=
          mul_le_mul (div_le_self r0 (m1 p)) h1 (Hn_nonneg mnn unn L0.le P1 _ _ _) r0
        have := exp_pos (r * L * y)
        nlinarith
    have := gm (left_mem_Icc.mpr hs.1.1) (right_mem_Icc.mpr hs.1.1) hs.1.1
    simp only [U0, mul_zero, exp_zero, mul_one] at this
    have q : U s p * exp (r * L * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2 (exp_pos _).le
    linarith [u00 p]
  -- the extremal system at r = J
  obtain ⟨U, U0, hU⟩ := sol J J0.le
  have Up := pos J J0.le U U0 hU
  have tauN : ∀ x ∈ Icc (0:ℝ) 1, tau x ≤ N := fun x hx =>
    tau1 ▸ tmono hx (right_mem_Icc.mpr zero_le_one) hx.2
  have Gbd : ∀ x ∈ Icc (0:ℝ) 1, G (Icc 1 R) (tau x) ≤ Gb := by
    intro x hx
    refine (G_le hM hM.max_mem _).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_right (tauN x hx) R0.le)) R0.le
  set D : K → ℝ → ℝ := fun q x => mm q * (log (uu q) - log (U x q)) - tau x with hD
  have D0 : ∀ q, D q 0 = 0 := fun q => by simp [hD, U0, tau0]
  have Dd : ∀ q : K, ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (D q)
      (J * (Hn mm uu L P N0 (U x) (U x q) / U x q) - J * G (Icc 1 R) (tau x)) (Icc 0 1) x := by
    intro q x hx
    have d1 := ((ev J U hU q x hx).log (Up q x hx).ne').const_sub (log (uu q)) |>.const_mul (mm q)
    refine (d1.sub (ht x hx).1.hasDerivWithinAt).congr_deriv ?_
    have := (m0 q).ne'
    have := (Up q x hx).ne'
    field_simp
  have energy : ∀ q : K, ∀ x ∈ Icc (0:ℝ) 1, ∀ d : ℝ, -d ≤ D q x → 0 ≤ d →
      U x q * (mm q * exp (tau x / mm q)) * exp (-d) ≤ mm q * uu q := by
    intro q x hx d hd d0
    have w0 := Up q x hx
    have e : uu q = U x q * exp ((tau x + D q x) / mm q) := by
      have : (tau x + D q x) / mm q = log (uu q) - log (U x q) := by
        have := (m0 q).ne'
        simp only [hD]; field_simp; ring
      rw [this, exp_sub, exp_log (u00 q), exp_log w0]; field_simp
    have le : exp (tau x / mm q) * exp (-d) ≤ exp ((tau x + D q x) / mm q) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      rw [add_div]
      refine add_le_add le_rfl ?_
      rw [le_div_iff₀ (m0 q)]
      nlinarith [m1 q]
    calc U x q * (mm q * exp (tau x / mm q)) * exp (-d)
        = mm q * (U x q * (exp (tau x / mm q) * exp (-d))) := by ring
      _ ≤ mm q * (U x q * exp ((tau x + D q x) / mm q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le w0.le) (mnn q)
      _ = mm q * uu q := by rw [← e]
  -- every body sheds at least tau
  have Dnn : ∀ q : K, ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D q x := by
    set C := J * L + 1 with hC
    have pert : ∀ k > 0, ∀ q : K, ∀ x ∈ Icc (0:ℝ) 1, 0 < D q x + k * exp (C * x) := by
      intro k k0 q x hx
      by_contra hn
      push Not at hn
      set S : Set (ℝ × K) := Icc 0 1 ×ˢ univ with hS
      have Uc : ContinuousOn U (Icc 0 1) := fun t htt => (hU t htt).continuousWithinAt
      have vc : ContinuousOn (fun z : ℝ × K => U z.1 z.2) S := by
        have : ContinuousOn (fun z : ℝ × K => (U z.1, z.2)) S :=
          (Uc.comp continuousOn_fst (fun z hz => (mem_prod.mp hz).1)).prodMk continuousOn_snd
        exact continuous_eval.comp_continuousOn this
      have fc : ContinuousOn (fun z : ℝ × K => D z.2 z.1 + k * exp (C * z.1)) S := by
        refine ContinuousOn.add (ContinuousOn.sub ?_ (tc.comp continuousOn_fst (fun z hz => (mem_prod.mp hz).1)))
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_fst))).continuousOn
        refine (mm.continuous.comp continuous_snd).continuousOn.mul (ContinuousOn.sub ?_ ?_)
        · exact ((uu.continuous.comp continuous_snd).continuousOn).log (fun z _ => (u00 z.2).ne')
        · exact vc.log (fun z hz => (Up z.2 z.1 (mem_prod.mp hz).1).ne')
      have Zc : IsCompact (S ∩ (fun z : ℝ × K => D z.2 z.1 + k * exp (C * z.1)) ⁻¹' Iic 0) :=
        (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
          (fc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic)
          inter_subset_left
      obtain ⟨⟨x1, q1⟩, hz, zmin⟩ := Zc.exists_isMinOn (f := Prod.fst)
        ⟨(x, q), ⟨hx, trivial⟩, hn⟩ continuous_fst.continuousOn
      have hx1 : x1 ∈ Icc (0:ℝ) 1 := hz.1.1
      have le0 : D q1 x1 + k * exp (C * x1) ≤ 0 := hz.2
      have x10 : 0 < x1 := by
        rcases hx1.1.lt_or_eq with h | h
        · exact h
        · rw [← h, D0, mul_zero, exp_zero] at le0; linarith
      have before : ∀ q' : K, ∀ y ∈ Ico 0 x1, 0 < D q' y + k * exp (C * y) := by
        intro q' y hy
        by_contra hc
        push Not at hc
        have : (y, q') ∈ S ∩ (fun z : ℝ × K => D z.2 z.1 + k * exp (C * z.1)) ⁻¹' Iic 0 :=
          ⟨⟨⟨hy.1, hy.2.le.trans hx1.2⟩, trivial⟩, hc⟩
        exact absurd (zmin this) (not_le.mpr hy.2)
      have at1 : ∀ q' : K, 0 ≤ D q' x1 + k * exp (C * x1) := by
        intro q'
        have cf : ContinuousWithinAt (fun y => D q' y + k * exp (C * y)) (Ico 0 x1) x1 := by
          refine ((Dd q' x1 hx1).continuousWithinAt.add ?_).mono
            (fun y hy => ⟨hy.1, hy.2.le.trans hx1.2⟩)
          exact (by fun_prop : Continuous fun y => k * exp (C * y)).continuousWithinAt
        have : (𝓝[Ico 0 x1] x1).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico x10.ne]
          exact ⟨x10.le, le_rfl⟩
        exact ge_of_tendsto cf (eventually_nhdsWithin_of_forall fun y hy => (before q' y hy).le)
      set d := k * exp (C * x1) with hd
      have d0 : 0 < d := mul_pos k0 (exp_pos _)
      have zero : D q1 x1 + d = 0 := le_antisymm le0 (at1 q1)
      have der : HasDerivWithinAt (fun y => D q1 y + k * exp (C * y))
          (J * (Hn mm uu L P N0 (U x1) (U x1 q1) / U x1 q1) - J * G (Icc 1 R) (tau x1) + d * C)
          (Icc 0 1) x1 := by
        have d2 : HasDerivAt (fun y => k * exp (C * y)) (d * C) x1 := by
          have := (((hasDerivAt_id x1).const_mul C).exp).const_mul k
          simp only [id, mul_one] at this
          rw [hd, mul_assoc]; exact this
        exact (Dd q1 x1 hx1).add d2.hasDerivWithinAt
      have np := deriv_nonpos_of_first_zero x10 hx1.2 der (before q1) zero
      have g0 := G_pos hM (tau x1)
      have gL : G (Icc 1 R) (tau x1) ≤ L := (Gbd x1 hx1).trans (by rw [hL]; linarith)
      have w0 := Up q1 x1 hx1
      have low : U x1 q1 * (G (Icc 1 R) (tau x1) * exp (-d)) ≤ Hn mm uu L P N0 (U x1) (U x1 q1) := by
        refine le_Hn mnn unn L0.le P1 N0 w0.le (mul_nonneg g0.le (exp_pos _).le) ?_ (fun q' => ?_)
        · refine (mul_le_of_le_one_right g0.le ?_).trans gL
          rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
        · have w' := Up q' x1 hx1
          have a := energy q' x1 hx1 d (by have := at1 q'; linarith) d0.le
          refine le_trans ?_ a
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (G_le hM q'.1.2 _) w'.le) (exp_pos _).le
      have low' : G (Icc 1 R) (tau x1) * exp (-d) ≤ Hn mm uu L P N0 (U x1) (U x1 q1) / U x1 q1 := by
        rw [le_div_iff₀ w0, mul_comm]; exact low
      have ex : 1 - d ≤ exp (-d) := by have := add_one_le_exp (-d); linarith
      have a1 : G (Icc 1 R) (tau x1) * (1 - d) ≤ Hn mm uu L P N0 (U x1) (U x1 q1) / U x1 q1 :=
        (mul_le_mul_of_nonneg_left ex g0.le).trans low'
      have a2 := mul_le_mul_of_nonneg_left a1 J0.le
      have a3 : J * G (Icc 1 R) (tau x1) * d ≤ J * L * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gL J0.le) d0.le
      have a4 : d * C = J * L * d + d := by rw [hC]; ring
      nlinarith
    intro q x hx
    by_contra hn
    push Not at hn
    have ee := exp_pos (C * x)
    have := pert (-(D q x) / exp (C * x)) (div_pos (by linarith) ee) q x hx
    rw [div_mul_cancel₀ _ ee.ne'] at this
    linarith
  have Dmono : ∀ q : K, MonotoneOn (D q) (Icc 0 1) := by
    intro q
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (Dd q x hx).continuousWithinAt)
      (f' := fun x => J * (Hn mm uu L P N0 (U x) (U x q) / U x q) - J * G (Icc 1 R) (tau x))
      (fun x hx => (Dd q x (interior_subset hx)).mono interior_subset) (fun x hx => ?_)
    have hx' : x ∈ Icc (0:ℝ) 1 := interior_subset hx
    have g0 := G_pos hM (tau x)
    have w0 := Up q x hx'
    have low : U x q * G (Icc 1 R) (tau x) ≤ Hn mm uu L P N0 (U x) (U x q) := by
      refine le_Hn mnn unn L0.le P1 N0 w0.le g0.le ((Gbd x hx').trans (by rw [hL]; linarith)) (fun q' => ?_)
      have a := energy q' x hx' 0 (by simpa using Dnn q' x hx') le_rfl
      rw [neg_zero, exp_zero, mul_one] at a
      exact (mul_le_mul_of_nonneg_left (G_le hM q'.1.2 _) (Up q' x hx').le).trans a
    have : G (Icc 1 R) (tau x) ≤ Hn mm uu L P N0 (U x) (U x q) / U x q := by
      rw [le_div_iff₀ w0, mul_comm]; exact low
    have := mul_le_mul_of_nonneg_left this J0.le
    linarith
  -- rigidity: a body that sheds exactly tau forces others to do the same
  let Pr : ℝ → ℝ → Prop := fun s u => ∃ (j : ℤ) (a : ℝ) (hs : s ∈ Icc (1:ℝ) R) (ha : a ∈ A),
    u = P ^ j * a ∧ ∃ x ∈ Icc (0:ℝ) 1, s ≤ tau x ∧ D (⟨s, hs⟩, ⟨a, ha⟩) x = 0
  have step0 : ∀ s u s' (hs : s ∈ Icc (1:ℝ) R) (hu : u ∈ A), (∃ x ∈ Icc (0:ℝ) 1,
      s ≤ tau x ∧ D (⟨s, hs⟩, ⟨u, hu⟩) x = 0) → s' ∈ Icc 1 s → Pr s' (u * exp (1 - s' / s)) := by
    rintro s u s' hs hu ⟨X, hX, sX, DX⟩ hs'
    set p : K := (⟨s, hs⟩, ⟨u, hu⟩) with hp
    have s'R : s' ∈ Icc (1:ℝ) R := ⟨hs'.1, hs'.2.trans hs.2⟩
    have s'0 : 0 < s' := lt_of_lt_of_le one_pos hs'.1
    obtain ⟨x, hx, tx⟩ := intermediate_value_Icc hX.1 (tc.mono (Icc_subset_Icc_right hX.2))
      (show s' ∈ Icc (tau 0) (tau X) by rw [tau0]; exact ⟨s'0.le, hs'.2.trans sX⟩)
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hX.2⟩
    have x0 : 0 < x := by
      rcases hx.1.lt_or_eq with h | h
      · exact h
      · rw [← h, tau0] at tx; linarith
    have Dz : ∀ y ∈ Icc 0 x, D p y = 0 := by
      intro y hy
      have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hy.1, hy.2.trans hx1.2⟩
      refine le_antisymm ?_ (Dnn p y hy1)
      exact (Dmono p hy1 hX (hy.2.trans hx.2)).trans_eq DX
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx1.2
    have der0 : HasDerivWithinAt (D p) 0 (Icc 0 x) x :=
      (hasDerivWithinAt_const x (Icc 0 x) (0:ℝ)).congr (fun y hy => Dz y hy)
        (Dz x (right_mem_Icc.mpr x0.le))
    have der := (Dd p x hx1).mono sub
    have eqd := (uniqueDiffOn_Icc x0 x (right_mem_Icc.mpr x0.le)).eq_deriv _ der der0
    set w := U x p with hw
    have w0 : 0 < w := Up p x hx1
    set g := G (Icc 1 R) (tau x) with hg
    have g0 : 0 < g := G_pos hM _
    have gL : g < L := lt_of_le_of_lt (Gbd x hx1) (by rw [hL]; linarith)
    have Heq : Hn mm uu L P N0 (U x) w = w * g := by
      have : J * (Hn mm uu L P N0 (U x) w / w - g) = 0 := by rw [mul_sub]; exact eqd
      have := (mul_eq_zero.mp this).resolve_left J0.ne'
      have : Hn mm uu L P N0 (U x) w / w = g := by linarith
      rw [div_eq_iff w0.ne'] at this
      rw [this, mul_comm]
    obtain ⟨k, _, hk⟩ := Hn_attain mnn unn L0.le P1 w0 gL Heq
    set pk : ℝ := P ^ k with hpk
    have pk0 : 0 < pk := zpow_pos P0 _
    set z := w / pk with hz
    have z0 : 0 < z := div_pos w0 pk0
    have Hz : H mm uu L (U x) z = z * g := by
      have h1 : pk * H mm uu L (U x) z = w * g := hk
      rw [hz] at h1 ⊢
      field_simp
      field_simp at h1
      linarith
    have fc : Continuous (fun q => mm q * uu q + L * |z - U x q|) :=
      (mm.continuous.mul uu.continuous).add
        (continuous_const.mul ((continuous_const.sub (U x).continuous).abs))
    obtain ⟨q, -, qmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := K)) fc.continuousOn
    have qinf : (⨅ q, (mm q * uu q + L * |z - U x q|)) = mm q * uu q + L * |z - U x q| :=
      le_antisymm (ciInf_le (bdd mnn unn L0.le _ _) q) (le_ciInf fun q' => qmin (mem_univ q'))
    have val : mm q * uu q + L * |z - U x q| = z * g := by
      unfold H at Hz
      rw [qinf, max_eq_left z0.le] at Hz
      have : z * g < L * z := by rw [mul_comm L]; exact mul_lt_mul_of_pos_left gL z0
      rcases min_choice (L * z) (mm q * uu q + L * |z - U x q|) with h | h
      · rw [h] at Hz; linarith
      · rw [h] at Hz; exact Hz
    have en := energy q x hx1 0 (by simpa using Dnn q x hx1) le_rfl
    rw [neg_zero, exp_zero, mul_one] at en
    have gq : g ≤ mm q * exp (tau x / mm q) := G_le hM q.1.2 _
    have vq : 0 < U x q := Up q x hx1
    have le1 : U x q * g ≤ mm q * uu q := (mul_le_mul_of_nonneg_left gq vq.le).trans en
    have Uq : U x q = z := by
      have a : (z - U x q) * g ≤ |z - U x q| * g := mul_le_mul_of_nonneg_right (le_abs_self _) g0.le
      have b : |z - U x q| * (L - g) ≤ 0 := by nlinarith
      have c : |z - U x q| ≤ 0 := by
        by_contra hc
        push Not at hc
        exact absurd b (not_le.mpr (mul_pos hc (sub_pos.mpr gL)))
      have := abs_nonpos_iff.mp c
      linarith
    rw [Uq, sub_self, abs_zero, mul_zero, add_zero] at val
    rw [Uq] at en
    have mg : mm q * exp (tau x / mm q) = g :=
      le_antisymm (le_of_mul_le_mul_left (en.trans_eq val) z0) gq
    have gs : g ≤ s' * exp 1 := by
      have e : s' * exp (tau x / s') = s' * exp 1 := by rw [tx, div_self s'0.ne']
      exact (G_le hM s'R (tau x)).trans_eq e
    have mq : mm q = s' := by
      have m0q := m0 q
      by_contra hne
      have t0 : 0 < s' / mm q := div_pos s'0 m0q
      have t1 : s' / mm q ≠ 1 := fun h => hne ((div_eq_one_iff_eq m0q.ne').mp h).symm
      have lt := log_lt_sub_one_of_pos t0 t1
      have le : mm q * exp (s' / mm q) ≤ s' * exp 1 := by
        rw [← tx]; rw [mg]; rwa [tx]
      have := log_le_log (mul_pos m0q (exp_pos _)) le
      rw [log_mul m0q.ne' (exp_pos _).ne', log_mul s'0.ne' (exp_pos _).ne', log_exp, log_exp] at this
      rw [log_div s'0.ne' m0q.ne'] at lt
      linarith
    have ge : g = s' * exp 1 := by rw [← mg, mq, tx, div_self s'0.ne']
    have uq : uu q = z * exp 1 := by
      rw [mq, ge] at val
      exact mul_left_cancel₀ s'0.ne' (by rw [val]; ring)
    have wval : w = u * exp (-(s' / s)) := by
      have := Dz x (right_mem_Icc.mpr x0.le)
      have s0 : 0 < s := lt_of_lt_of_le one_pos hs.1
      have u0' : 0 < u := Apos hu
      have h1 : s * (log u - log w) - tau x = 0 := this
      rw [tx] at h1
      have h2 : log w = log (u * exp (-(s' / s))) := by
        rw [log_mul u0'.ne' (exp_pos _).ne', log_exp]
        have : log u - log w = s' / s := by rw [eq_div_iff s0.ne']; linarith
        linarith
      exact log_injOn_pos w0 (mul_pos u0' (exp_pos _)) h2
    have uqv : u * exp (1 - s' / s) = P ^ k * uu q := by
      have e1 : pk * z = w := by rw [hz]; field_simp
      rw [← hpk, uq, ← mul_assoc, e1, wval, mul_assoc, ← exp_add]
      congr 2; ring
    refine ⟨k, uu q, s'R, q.2.2, uqv, x, hx1, le_of_eq tx.symm, ?_⟩
    have qe : ((⟨s', s'R⟩, ⟨uu q, q.2.2⟩) : K) = q :=
      Prod.ext (Subtype.ext mq.symm) (Subtype.ext rfl)
    rw [qe]
    show mm q * (log (uu q) - log (U x q)) - tau x = 0
    rw [Uq, uq, mq, tx, log_mul z0.ne' (exp_pos _).ne', log_exp]
    ring
  have step : ∀ s u s', Pr s u → s' ∈ Icc 1 s → Pr s' (u * exp (1 - s' / s)) := by
    rintro s u s' ⟨j, a, hs, haa, rfl, hx⟩ hs'
    obtain ⟨k, b, s'R, hb, e, hx'⟩ := step0 s a s' hs haa hx hs'
    refine ⟨j + k, b, s'R, hb, ?_, hx'⟩
    rw [mul_assoc, e, ← mul_assoc, ← zpow_add₀ P0.ne']
  -- the heaviest bodies stop strictly inside the stroke
  have RI : R ∈ Icc (1:ℝ) R := ⟨R1.le, le_rfl⟩
  have logeps : log eps = -(N / R) := by
    rw [hN, one_div, log_inv]; field_simp
  have heavy : ∀ a (ha : a ∈ A), U 1 (⟨R, RI⟩, ⟨a, ha⟩) < eps * a := by
    intro a ha
    by_contra hn
    push Not at hn
    have a0 : 0 < a := Apos ha
    set p : K := (⟨R, RI⟩, ⟨a, ha⟩) with hp
    have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have D1 : D p 1 = 0 := by
      refine le_antisymm ?_ (Dnn p 1 one)
      have h1 := log_le_log (mul_pos e0 a0) hn
      rw [log_mul e0.ne' a0.ne', logeps] at h1
      show R * (log a - log (U 1 p)) - tau 1 ≤ 0
      have h2 := mul_le_mul_of_nonneg_left (show log a - log (U 1 p) ≤ N / R by linarith) R0.le
      rw [mul_div_cancel₀ _ R0.ne'] at h2
      rw [tau1]; linarith
    have start : Pr R a := ⟨0, a, RI, ha, by simp, 1, one, by rw [tau1]; exact RN, D1⟩
    have chain : ∀ l ∈ Ico 0 (log R), a * exp l ∈ per P A := by
      intro l hl
      have lim := tendsto_one_add_div_pow_exp (-l)
      have big : R⁻¹ < exp (-l) := by
        rw [exp_neg]
        have := exp_lt_exp.mpr hl.2
        rw [exp_log R0] at this
        exact (inv_lt_inv₀ R0 (exp_pos _)).mpr this
      obtain ⟨n, hn1, hn2⟩ := ((lim.eventually (eventually_gt_nhds big)).and
        (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop l))).exists
      have n0 : (0:ℝ) < n := lt_of_le_of_lt hl.1 hn2
      set r : ℝ := 1 + -l / n with hr
      have r0 : 0 < r := by
        have : l / n < 1 := by rw [div_lt_one n0]; exact hn2
        rw [hr, neg_div]; linarith
      have r1 : r ≤ 1 := by
        have : 0 ≤ l / n := div_nonneg hl.1 n0.le
        rw [hr, neg_div]; linarith
      have Rn : 1 ≤ R * r ^ n := by
        have := mul_lt_mul_of_pos_left hn1 R0
        rw [mul_inv_cancel₀ R0.ne'] at this
        exact this.le
      have ind : ∀ k : ℕ, k ≤ n → Pr (R * r ^ k) (a * exp (k * (1 - r))) := by
        intro k
        induction k with
        | zero => intro _; simpa using start
        | succ k ih =>
          intro hk
          have h1 := ih (Nat.le_of_succ_le hk)
          have sk : 0 < R * r ^ k := mul_pos R0 (pow_pos r0 _)
          have low : 1 ≤ R * r ^ (k + 1) :=
            Rn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0.le r1 hk) R0.le)
          have up : R * r ^ (k + 1) ≤ R * r ^ k := by
            rw [pow_succ, ← mul_assoc]; exact mul_le_of_le_one_right sk.le r1
          have h2 := step _ _ _ h1 ⟨low, up⟩
          have e1'' : R * r ^ (k + 1) / (R * r ^ k) = r := by
            rw [pow_succ, ← mul_assoc, mul_div_cancel_left₀ _ sk.ne']
          rw [e1''] at h2
          have e2 : a * exp (k * (1 - r)) * exp (1 - r) = a * exp (((k + 1 : ℕ) : ℝ) * (1 - r)) := by
            rw [mul_assoc, ← exp_add]; push_cast; ring_nf
          rwa [e2] at h2
      obtain ⟨j, b, _, hb, e, _⟩ := ind n le_rfl
      have : (n:ℝ) * (1 - r) = l := by rw [hr]; field_simp; ring
      rw [this] at e
      exact ⟨j, b, hb, e⟩
    refine gap a ha (fun y hy => ?_)
    have lR : 0 < log R := log_pos R1
    have cl : IsClosed (per P A ∩ Icc a (R * a)) := by
      obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (R * a / amin) P1
      obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt (Bu / a) P1
      have e : per P A ∩ Icc a (R * a)
          = (⋃ k ∈ Finset.Icc (-(n2:ℤ)) (n1:ℤ), (fun b => P ^ k * b) '' A) ∩ Icc a (R * a) := by
        ext v
        constructor
        · rintro ⟨⟨k, b, hb, rfl⟩, hv⟩
          refine ⟨mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, b, hb, rfl⟩, hv⟩
          · by_contra hc
            push Not at hc
            have h1 : P ^ k ≤ (P ^ n2)⁻¹ := by
              rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ P1.le hc.le
            have h2 : P ^ k * b ≤ (P ^ n2)⁻¹ * Bu :=
              mul_le_mul h1 (hBu hb) (Apos hb).le (inv_nonneg.mpr (pow_nonneg P0.le _))
            have h3 : (P ^ n2)⁻¹ * Bu < a := by
              rw [inv_mul_lt_iff₀ (pow_pos P0 _)]
              rwa [div_lt_iff₀ a0] at hn2
            exact absurd hv.1 (not_le.mpr (lt_of_le_of_lt h2 h3))
          · by_contra hc
            push Not at hc
            have h1 : P ^ n1 ≤ P ^ k := by
              rw [← zpow_natCast]; exact zpow_le_zpow_right₀ P1.le hc.le
            rw [div_lt_iff₀ amin0] at hn1
            have h2 : P ^ n1 * amin ≤ P ^ k * b :=
              mul_le_mul h1 (hamin hb) amin0.le (zpow_nonneg P0.le _)
            exact absurd hv.2 (not_le.mpr (lt_of_lt_of_le hn1 h2))
        · rintro ⟨h, hv⟩
          obtain ⟨k, _, b, hb, rfl⟩ := mem_iUnion₂.mp h
          exact ⟨⟨k, b, hb, rfl⟩, hv⟩
      rw [e]
      exact (isClosed_biUnion_finset (fun k _ =>
        (Ac.image (continuous_const.mul continuous_id)).isClosed)).inter isClosed_Icc
    have sub : (fun l => a * exp l) '' Icc 0 (log R) ⊆ per P A ∩ Icc a (R * a) := by
      rw [← closure_Ico lR.ne]
      refine (image_closure_subset_closure_image (by fun_prop)).trans ?_
      refine closure_minimal ?_ cl
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨chain l hl, le_mul_of_one_le_right a0.le (one_le_exp hl.1), ?_⟩
      have := exp_lt_exp.mpr hl.2
      rw [exp_log R0] at this
      rw [mul_comm R]; exact mul_le_mul_of_nonneg_left this.le a0.le
    have y0 : 0 < y := lt_of_lt_of_le a0 hy.1
    refine (sub ⟨log (y / a), ⟨log_nonneg ((one_le_div a0).mpr hy.1), ?_⟩, ?_⟩).1
    · exact log_le_log (div_pos y0 a0) ((div_le_iff₀ a0).mpr hy.2)
    · show a * exp (log (y / a)) = y
      rw [exp_log (div_pos y0 a0)]; field_simp
  -- so every body has a uniform margin
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have all : ∀ p : K, U 1 p - eps * uu p < 0 := by
    intro p
    rcases (mR p).lt_or_eq with lt | eq
    · have d := Dnn p 1 one
      have h1 : log (U 1 p) < log (uu p) + log eps := by
        have h2 : N ≤ mm p * (log (uu p) - log (U 1 p)) := by
          have : 0 ≤ mm p * (log (uu p) - log (U 1 p)) - tau 1 := d
          rw [tau1] at this; linarith
        have h3 : N / R < log (uu p) - log (U 1 p) := by
          rw [div_lt_iff₀ R0]
          have pos' : 0 < log (uu p) - log (U 1 p) := by
            by_contra hc
            push Not at hc
            have := mul_nonpos_of_nonneg_of_nonpos (mnn p) hc
            linarith
          have := mul_lt_mul_of_pos_left lt pos'
          linarith
        rw [logeps]; linarith
      have := exp_lt_exp.mpr h1
      rw [exp_add, exp_log (Up p 1 one), exp_log (u00 p), exp_log e0] at this
      linarith
    · have : p = (⟨R, RI⟩, ⟨(p.2 : ℝ), p.2.2⟩) := Prod.ext (Subtype.ext eq) rfl
      have h := heavy p.2 p.2.2
      rw [← this] at h
      have h' : U 1 p < eps * uu p := h
      linarith
  obtain ⟨p0, -, p0max⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := K))
    ((U 1).continuous.sub (continuous_const.mul uu.continuous) :
      Continuous (fun p => U 1 p - eps * uu p)).continuousOn
  set eta := -(U 1 p0 - eps * uu p0) with heta
  have eta0 : 0 < eta := by rw [heta]; linarith [all p0]
  -- continuity in the ratio
  set KL := J * L * (1 + Q) with hKL
  have KL0 : 0 < KL := by positivity
  set c := B / KL * (exp KL - 1) with hc
  have c0 : 0 ≤ c := mul_nonneg (div_nonneg B0 KL0.le) (by linarith [add_one_le_exp KL])
  set dlt := min (J / 2) (eta / (2 * (c + 1))) with hdlt
  have dlt0 : 0 < dlt := lt_min (by linarith) (div_pos eta0 (by linarith))
  set r := J - dlt with hr
  have r0 : 0 ≤ r := by
    have : dlt ≤ J / 2 := min_le_left _ _
    linarith
  have rJ : r < J := by linarith
  obtain ⟨V, V0, hV⟩ := sol r r0
  have Vp := pos r r0 V V0 hV
  have toIci : ∀ (W : ℝ → C(K, ℝ)) (W' : ℝ → C(K, ℝ)),
      (∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt W (W' t) (Icc 0 1) t) →
      ContinuousOn W (Icc 0 1) ∧ ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt W (W' t) (Ici t) t :=
    fun W W' h => ⟨fun t htt => (h t htt).continuousWithinAt, fun t htt =>
      (h t (Ico_subset_Icc_self htt)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem htt)⟩
  have gr := dist_le_of_approx_trajectories_ODE (v := fun _ => F J) (K := (J * L * (1 + Q)).toNNReal)
    (a := 0) (b := 1) (f := U) (g := V) (f' := fun t => F J (U t)) (g' := fun t => F r (V t))
    (εf := 0) (εg := dlt * B) (δ := 0) (fun _ => Flip J J0.le) (toIci U _ hU).1 (toIci U _ hU).2
    (fun t _ => by simp) (toIci V _ hV).1 (toIci V _ hV).2
    (fun t _ => by
      refine (ContinuousMap.dist_le (mul_nonneg dlt0.le B0)).mpr (fun p => ?_)
      rw [Real.dist_eq, Fap, Fap, ← sub_mul, abs_mul]
      refine mul_le_mul ?_ (Hb _ _) (abs_nonneg _) dlt0.le
      have e : -(r / mm p) - -(J / mm p) = dlt / mm p := by rw [hr]; ring
      rw [e, abs_of_nonneg (div_nonneg dlt0.le (mnn p))]
      exact div_le_self dlt0.le (m1 p))
    (by rw [U0, V0, dist_self]) 1 one
  rw [Real.coe_toNNReal _ (by positivity), ← hKL, gronwallBound_of_K_ne_0 KL0.ne'] at gr
  simp only [zero_mul, zero_add, sub_zero, mul_one] at gr
  have close : dist (U 1) (V 1) < eta := by
    have e : dlt * B / KL * (exp KL - 1) = dlt * c := by rw [hc]; ring
    rw [e] at gr
    refine lt_of_le_of_lt gr ?_
    have h1 : dlt ≤ eta / (2 * (c + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * (c + 1))] at h1
    nlinarith
  have stopV : ∀ p : K, V 1 p ≤ eps * uu p := by
    intro p
    have a : U 1 p - eps * uu p ≤ -eta := by
      have : U 1 p - eps * uu p ≤ U 1 p0 - eps * uu p0 := p0max (mem_univ p)
      rw [heta]; linarith
    have b : |U 1 p - V 1 p| ≤ dist (U 1) (V 1) := by
      rw [← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist p
    have := (neg_le_abs _).trans b
    linarith
  -- the device
  set Phi : ℝ → ℝ → ℝ := fun x w => r * Hinf mm uu L P (V x) w with hPhi
  have Vc : ContinuousOn V (Icc 0 1) := fun t htt => (hV t htt).continuousWithinAt
  have PhiL : ∀ x w z, |Phi x w - Phi x z| ≤ r * L * |w - z| := by
    intro x w z
    simp only [hPhi]
    rw [← mul_sub, abs_mul, abs_of_nonneg r0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Hinf_lip mnn unn L0.le P1 (V x) w z) r0
  have adm : Admissible Phi := by
    refine ⟨?_, fun x _ w _ => mul_nonneg r0 (Hinf_nonneg mnn unn L0.le P1 _ _), fun a b _ => ?_⟩
    · intro p0 hp0
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L * (p0.2 + 1) / amin) P1
      set N : ℤ := (n:ℤ) with hNd
      have N0' : 0 ≤ N := Int.natCast_nonneg _
      have hN' : L * (p0.2 + 1) ≤ P ^ N * amin := by
        rw [div_lt_iff₀ amin0] at hn
        rw [hNd, zpow_natCast]; exact hn.le
      have c1 : ContinuousOn (fun p : ℝ × ℝ => r * Hn mm uu L P N (V p.1) p.2)
          (Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := by
        refine continuousOn_const.mul (Continuous.comp_continuousOn
          (g := fun z : C(K, ℝ) × ℝ => Hn mm uu L P N z.1 z.2) (f := fun p : ℝ × ℝ => (V p.1, p.2))
          (Hn_cont mnn unn L0.le P1 N) ?_)
        exact (Vc.comp continuousOn_fst (fun p (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) => hp.1)).prodMk
          continuousOn_snd
      have eq : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ), p.2 < p0.2 + 1 →
          Phi p.1 p.2 = r * Hn mm uu L P N (V p.1) p.2 := by
        intro p hp lt
        simp only [hPhi]
        rw [Hinf_eq_Hn mnn unn L0.le P1 N0' ha hN' amin0.le (fun q => (Vp q p.1 hp.1).le)
          (le_of_lt hp.2) lt.le]
      refine (c1 p0 hp0).congr_of_eventuallyEq ?_ (eq p0 hp0 (lt_add_one _))
      have : ∀ᶠ p in 𝓝[Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)] p0, p.2 < p0.2 + 1 :=
        nhdsWithin_le_nhds ((continuous_snd.tendsto p0).eventually (gt_mem_nhds (lt_add_one _)))
      filter_upwards [this, self_mem_nhdsWithin] with p h1 h2
      exact eq p h2 h1
    · refine ⟨(r * L).toNNReal, fun x _ => LipschitzOnWith.of_dist_le_mul (fun w _ z _ => ?_)⟩
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg r0 L0.le)]
      exact PhiL x w z
  -- speeds never exceed their initial values
  have Vle : ∀ p : K, ∀ t ∈ Icc (0:ℝ) 1, V t p ≤ uu p := by
    intro p t htt
    have anti : AntitoneOn (fun s => V s p) (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun s hs => (ev r V hV p s hs).continuousWithinAt)
        (f' := fun s => -(r / mm p) * Hn mm uu L P N0 (V s) (V s p))
        (fun s hs => (ev r V hV p s (interior_subset hs)).mono interior_subset) (fun s _ => ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg r0 (mnn p)))
        (Hn_nonneg mnn unn L0.le P1 _ _ _)
    have := anti (left_mem_Icc.mpr zero_le_one) htt htt.1
    simpa [V0] using this
  have PhiV : ∀ p : K, ∀ j : ℤ, ∀ t ∈ Icc (0:ℝ) 1,
      Phi t (P ^ j * V t p) = P ^ j * (r * Hn mm uu L P N0 (V t) (V t p)) := by
    intro p j t htt
    simp only [hPhi]
    rw [Hinf_scale P1, Hinf_eq_Hn mnn unn L0.le P1 N00 ha hN0 amin0.le (fun q => (Vp q t htt).le)
      (Vp p t htt).le ((Vle p t htt).trans (hBu p.2.2))]
    ring
  have solves : ∀ p : K, ∀ j : ℤ, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s => P ^ j * V s p) (-(Phi t (P ^ j * V t p) / mm p)) (Icc 0 1) t := by
    intro p j t htt
    refine ((ev r V hV p t htt).const_mul (P ^ j)).congr_deriv ?_
    rw [PhiV p j t htt]; ring
  -- every motion of an arriving body is the corresponding rescaled component of V
  have uniq : ∀ (p : K) (j : ℤ) (X : ℝ), X ∈ Icc (0:ℝ) 1 → ∀ v,
      Motion Phi (mm p) (P ^ j * uu p) X v → v X = P ^ j * V X p := by
    intro p j X hX v mv
    have sub : Icc 0 X ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hX.2
    have conv : ∀ (f f' : ℝ → ℝ), (∀ t ∈ Icc 0 X, HasDerivWithinAt f (f' t) (Icc 0 X) t) →
        ContinuousOn f (Icc 0 X) ∧ ∀ t ∈ Ico 0 X, HasDerivWithinAt f (f' t) (Ici t) t :=
      fun f f' h => ⟨fun t htt => (h t htt).continuousWithinAt, fun t htt =>
        (h t (Ico_subset_Icc_self htt)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem htt)⟩
    have c1 := conv v (fun t => -(Phi t (v t) / mm p)) mv.ode
    have c2 := conv (fun t => P ^ j * V t p) (fun t => -(Phi t (P ^ j * V t p) / mm p))
      (fun t htt => (solves p j t (sub htt)).mono sub)
    have lip : ∀ t : ℝ, LipschitzOnWith (r * L).toNNReal (fun w => -(Phi t w / mm p)) univ := by
      intro t
      refine LipschitzOnWith.of_dist_le_mul (fun w _ z _ => ?_)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg r0 L0.le), neg_sub_neg,
        ← sub_div, abs_div, abs_of_pos (m0 p), abs_sub_comm (Phi t z)]
      exact (div_le_self (abs_nonneg _) (m1 p)).trans (PhiL t w z)
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t w => -(Phi t w / mm p))
      (s := fun _ => univ) (fun t _ => lip t) c1.1 c1.2 (fun _ _ => trivial) c2.1 c2.2
      (fun _ _ => trivial) (by rw [mv.init]; show P ^ j * uu p = P ^ j * V 0 p; rw [V0])
      (right_mem_Icc.mpr hX.1)
  refine ⟨r, rJ, Phi, adm, ⟨?_, ?_⟩, fun m hm u0 hu => ?_⟩
  · intro m hm u0 ⟨j, a, haa, e⟩ X hX v mv
    subst e
    set p : K := (⟨m, hm⟩, ⟨a, haa⟩) with hp
    have e := uniq p j X hX v mv
    rw [e, PhiV p j X hX]
    show P ^ j * (r * Hn mm uu L P N0 (V X) (V X p)) ≤ r * m * (P ^ j * a)
    have h1 : Hn mm uu L P N0 (V X) (V X p) ≤ m * a := Hn_body mnn unn L0.le P1 N00 (V X) p
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 r0)
      (zpow_nonneg P0.le j)
    exact h2.trans_eq (by ring)
  · intro m hm u0 ⟨j, a, haa, e⟩ v mv
    subst e
    set p : K := (⟨m, hm⟩, ⟨a, haa⟩) with hp
    have e := uniq p j 1 one v mv
    rw [e]
    have h1 : V 1 p ≤ eps * a := stopV p
    exact (mul_le_mul_of_nonneg_left h1 (zpow_nonneg P0.le j)).trans_eq (by ring)
  · obtain ⟨j, a, haa, e⟩ := hu
    subst e
    set p : K := (⟨m, hm⟩, ⟨a, haa⟩) with hp
    refine ⟨fun t => P ^ j * V t p, by show P ^ j * V 0 p = P ^ j * a; rw [V0]; rfl,
      fun t htt => mul_pos (zpow_pos P0 _) (Vp p t htt), fun t htt => solves p j t htt⟩

end ImpactGeneral
