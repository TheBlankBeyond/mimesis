import PriceOfLearning.GaussianSharpPrice

/-!
# One controller for all sizes, Gaussian sensor

The controller is not told the range of sizes. It knows `L = log (1/p)`, `δ` and `q`. Completion is in probability.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DiscreteLowerBound (GEx GPr GViolated ind cdwell ginfo)
open GaussianController GaussianSharpPrice
open CountingSharpPrice (demand demand_mono)

namespace GaussianAllSizes

section Range

variable (H : ℤ → ℝ) (v : ℝ≥0) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S k : ℕ) (p : ℝ)
variable (hHz : ∀ r < 0, H r = 0) (hρ : ∀ r < 0, ρ r < 0) (hp : 0 < p) (hp1 : p < 1)
include hHz hρ hp hp1

/-- One step leaves every type above the current level untouched. -/
lemma above_step (s : St) (b : ℝ) (a : ℕ) (ha : s.j < a) (hL : s.Sl a = 0) (hx : ¬ s.x a) (M : ℕ) :
    (step H v κ ρ S M k p s b).Sl a = 0 ∧ ¬ (step H v κ ρ S M k p s b).x a := by
  have hr : (s.j:ℤ) - a < 0 := by omega
  have h0 : GaussianController.llr H v ρ ((s.j:ℤ) - a) b = 0 := by
    unfold GaussianController.llr; rw [hHz _ hr, hHz _ (hρ _ hr), sub_zero, zero_div, zero_mul]
  have hL' : s.Sl a + GaussianController.llr H v ρ ((s.j:ℤ) - a) b = 0 := by rw [hL, h0, add_zero]
  have hx' : ¬ (s.x a ∨ Real.log (1/p) ≤ s.Sl a + GaussianController.llr H v ρ ((s.j:ℤ) - a) b) := by
    rintro (h | h)
    · exact hx h
    have : 0 < Real.log (1/p) := Real.log_pos (by rw [lt_div_iff₀ hp]; linarith)
    linarith
  unfold step; dsimp only
  split_ifs <;> exact ⟨hL', hx'⟩

lemma above_unexcluded (M : ℕ) (l : List ℝ) (a : ℕ) (ha : (st H v κ ρ S M k p l).j < a) :
    (st H v κ ρ S M k p l).Sl a = 0 ∧ ¬ (st H v κ ρ S M k p l).x a := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, id⟩
  | append_singleton l b ih =>
    have hm := st_mono H v κ ρ S M k p l [b]
    have h := ih (lt_of_le_of_lt hm ha)
    rw [st_append]
    exact above_step H v κ ρ S k p hHz hρ hp hp1 _ b a (lt_of_le_of_lt hm ha) h.1 h.2 M

omit hHz hρ hp hp1 in
lemma level_le (M : ℕ) (l : List ℝ) : (st H v κ ρ S M k p l).j ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton]
    rcases st_step H v κ ρ S M k p l b with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega

/-- The range is irrelevant once it exceeds the length of the history. -/
lemma st_range (M M' : ℕ) (l : List ℝ) (h : l.length + 1 ≤ M) (h' : l.length + 1 ≤ M') :
    st H v κ ρ S M k p l = st H v κ ρ S M' k p l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton] at h h'
    have e := ih (by omega) (by omega)
    rw [st_append, st_append, ← e]
    set s := st H v κ ρ S M k p l with hs
    have hj : s.j ≤ l.length := level_le H v κ ρ S k p M l
    have hfree := above_unexcluded H v κ ρ S k p hHz hρ hp hp1 M l (s.j + 1) (Nat.lt_succ_self _)
    rw [← hs] at hfree
    have h3 := above_step H v κ ρ S k p hHz hρ hp hp1 s b (s.j + 1) (Nat.lt_succ_self _)
      hfree.1 hfree.2 M
    have hx : ¬ (s.x (s.j+1) ∨ Real.log (1/p) ≤ s.Sl (s.j+1)
        + GaussianController.llr H v ρ ((s.j:ℤ) - (s.j+1 : ℕ)) b) := by
      have h4 := h3.2
      unfold step at h4; dsimp only at h4
      split_ifs at h4 <;> exact h4
    have hmh : ∀ x : ℕ → Prop, ¬ x (s.j+1) → mhat M x = mhat M' x := by
      intro x hx0
      classical
      have h1 := mhat_le M hx0
      have h2 := mhat_le M' hx0
      have s1 : ¬ x (mhat M x) ∨ mhat M x = M :=
        Nat.find_spec (p := fun a => ¬ x a ∨ a = M) ⟨M, Or.inr rfl⟩
      have s2 : ¬ x (mhat M' x) ∨ mhat M' x = M' :=
        Nat.find_spec (p := fun a => ¬ x a ∨ a = M') ⟨M', Or.inr rfl⟩
      have n1 : ¬ x (mhat M x) := s1.elim id (fun e => by
        have : M = s.j + 1 := by omega
        rw [e, this]; exact hx0)
      have n2 : ¬ x (mhat M' x) := s2.elim id (fun e => by
        have : M' = s.j + 1 := by omega
        rw [e, this]; exact hx0)
      exact le_antisymm (mhat_le M n2) (mhat_le M' n1)
    have htau : ∀ x : ℕ → Prop, ¬ x (s.j+1) → tau κ S M k x s.j = tau κ S M' k x s.j := by
      intro x hx0; unfold tau; rw [hmh x hx0]
    unfold step; dsimp only
    rw [htau (fun a => s.x a ∨ Real.log (1/p) ≤ s.Sl a + GaussianController.llr H v ρ ((s.j:ℤ) - a) b) hx]

end Range

/-- `GEx` sees the controller only at steps before the horizon. -/
lemma GEx_congr (H : ℤ → ℝ) (v : ℝ≥0) (lv lv' : Unit → ℕ → (ℕ → ℝ) → ℕ) (m : ℕ)
    (f f' : (ℕ → ℝ) → ℝ≥0∞) (hf : ∀ z, f z = f' z) :
    ∀ n j z, (∀ i < j + n, ∀ z', lv () i z' = lv' () i z') →
      GEx lv H v () m n j z f = GEx lv' H v () m n j z f' := by
  intro n
  induction n with
  | zero => intro j z _; exact hf z
  | succ n ih =>
    intro j z h
    show (∫⁻ y, _ ∂(gaussianReal (-H ((lv () j z : ℤ) - m)) v)) = ∫⁻ y, _ ∂(gaussianReal _ v)
    rw [h j (by omega)]
    exact lintegral_congr fun y => ih (j+1) _ (fun i hi z' => h i (by omega) z')

section Main

variable (H : ℤ → ℝ) (v : ℝ≥0) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S)
variable (hv : v ≠ 0) (hHm : Monotone H) (hHz : ∀ r < 0, H r = 0)
variable (hkm : Monotone k) (hkz : ∀ r < 0, k r = 0)
include hv hHm hHz hkm hkz

set_option maxHeartbeats 2000000 in
/-- Attainment with the controller's parameters chosen **before** the range `M`. -/
theorem upper_params (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ kp s1 Δ : ℕ, 1 ≤ kp ∧ s1 < Δ ∧ ∀ M ≥ M0, ∀ m ≤ M, ∀ R : ℕ, m ≤ R →
      (fun lv : Unit → ℕ → (ℕ → ℝ) → ℕ =>
        GPr lv H v ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (fun _ => 1) m
            (fun ω x => ind (GViolated lv ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (demand k L) S m ω x))
          ≤ ENNReal.ofReal (exp (-L))
        ∧ GPr lv H v ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (fun _ => 1) m
            (fun ω x => ind (lv ω ⌈(kstarG H v k S hS + δ) * L * M⌉₊ x < m + S))
          ≤ ENNReal.ofReal q)
      (glev H v (demand k L) (capRef Δ s1) S R kp (exp (-L))) := by
  classical
  set ks := kstarG H v k S hS with hks
  have hks0 : 0 ≤ ks := kstarG_nonneg H v k S hS hkm hkz
  set a := ks + δ/2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set kS := k ((S:ℤ) - 1) with hkS
  have hkS0 : 0 ≤ kS := CountingSharpPrice.k_nonneg k hkm hkz _
  have hdata : ∃ s1 < S, ¬ kS < a → k ((s1:ℤ) - 1) < a ∧ 1 < a * Jg H v s1 := by
    by_cases h : kS < a
    · exact ⟨0, hS, fun h' => absurd h h'⟩
    · obtain ⟨s1, h1, h2⟩ := (above H v k S hS hHm hHz hkm hkz a
        (by rw [ha, ← hks]; linarith)).resolve_left h
      exact ⟨s1, h1, fun _ => h2⟩
  obtain ⟨s1, hs1S, hs1⟩ := hdata
  set Δ := s1 + 1 with hΔ
  set X1 := a * Jg H v s1 with hX1
  set c := (X1 - 1) / 4 with hc
  set t := if kS < a then (1:ℝ)/2 else (X1 - 1) / (2 * X1) with htdef
  set ι := info H v (capRef Δ s1) s1 with hι
  have hinfo : ∀ u : ℕ, u ≤ s1 → info H v (capRef Δ s1) u = ginfo H v u := by
    intro u hu
    have h1 : H (capRef Δ s1 u) = 0 := hHz _ (by unfold capRef; omega)
    unfold info ginfo; rw [h1, sub_zero]
  have hJ : J H v (capRef Δ s1) (s1+1) = Jg H v s1 := by
    unfold J Jg
    exact sum_congr rfl (fun u hu => hinfo u (Nat.lt_succ_iff.1 (mem_range.1 hu)))
  have hmain : ¬ kS < a → 0 < c ∧ 0 < ι ∧ 0 < t ∧ t < 1 ∧ 1 + c ≤ (1 - t) * X1 := by
    intro h
    obtain ⟨-, h2⟩ := hs1 h
    have hX : 1 < X1 := h2
    have et : t = (X1 - 1) / (2 * X1) := by rw [htdef, ite_eq_right h]
    have hJpos : 0 < Jg H v s1 := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos ha0.le (not_lt.1 hn)
      rw [hX1] at hX
      linarith
    have hHs : 0 < H s1 := by
      rcases (H_nonneg H hHm hHz (s1:ℤ)).lt_or_eq with h' | h'
      · exact h'
      exfalso
      have : Jg H v s1 = 0 := by
        refine sum_eq_zero (fun r hr => ?_)
        have hr' : H r = 0 := le_antisymm
          (h' ▸ hHm (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)))
          (H_nonneg H hHm hHz _)
        simp [ginfo, hr']
      linarith
    have hv0 : (0:ℝ) < v := by
      have : 0 < v := pos_iff_ne_zero.2 hv
      exact_mod_cast this
    refine ⟨by rw [hc]; linarith, ?_, ?_, ?_, ?_⟩
    · rw [hι, hinfo s1 le_rfl]; unfold ginfo; positivity
    · rw [et]; exact div_pos (by linarith) (by linarith)
    · rw [et, div_lt_one (by linarith)]; linarith
    · have e : (1 - t) * X1 = (X1 + 1) / 2 := by
        have : X1 ≠ 0 := by positivity
        rw [et]; field_simp; ring
      rw [e, hc]; linarith
  set target := q * δ / (16 * (kS + 1)) with htg
  have htg0 : 0 < target := by rw [htg]; positivity
  set X := target * (1 - exp (-(t * (1-t) * ι))) with hX
  refine ⟨max (max 1 (4/δ)) (if kS < a then 1 else -Real.log X / (t * c)),
    max 1 (max ⌈8 * (a + 1) * S / δ⌉₊ ⌈16 * (kS+1) * (S+1) / (δ * q)⌉₊),
    fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL4 : 4/δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL0 : 0 < L := by linarith
  set kp := ⌈L * a⌉₊ with hkp
  have hkp1 : 1 ≤ kp := Nat.one_le_iff_ne_zero.2 (by
    rw [hkp]; exact (Nat.ceil_pos.2 (mul_pos hL0 ha0)).ne')
  have hkpU : (kp:ℝ) ≤ L * a + 1 := (Nat.ceil_lt_add_one (mul_nonneg hL0.le ha0.le)).le
  refine ⟨kp, s1, Δ, hkp1, by omega, fun M hM m hm R hR => ?_⟩
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast le_trans (le_max_left _ _) hM
  have hM0 : (0:ℝ) < M := by linarith
  have hMa0 : 8 * (a + 1) * S / δ ≤ M :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
  have hMa : 8 * (L * a + 1) * S / (L * δ) ≤ M := by
    refine le_trans ?_ hMa0
    rw [div_le_div_iff₀ (mul_pos hL0 hδ) hδ]
    have h1 : L * a + 1 ≤ L * (a + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1
      (show (0:ℝ) ≤ 8 * S * δ by positivity)
    nlinarith
  have hMb : 16 * (kS+1) * (S+1) / (δ * q) ≤ M :=
    le_trans (Nat.le_ceil _) (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
  set N := ⌈(ks + δ) * L * M⌉₊ with hN
  set p := exp (-L) with hp
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := exp_lt_one_iff.2 (by linarith)
  have hLp : Real.log (1/p) = L := by
    rw [hp, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hκ := demand_mono hkm hL0.le
  show GPr (glev H v (demand k L) (capRef Δ s1) S R kp p) H v ⌈(ks + δ) * L * M⌉₊ (fun _ => 1) m
        (fun ω x => ind (GViolated (glev H v (demand k L) (capRef Δ s1) S R kp p)
          ⌈(ks + δ) * L * M⌉₊ (demand k L) S m ω x)) ≤ ENNReal.ofReal p
      ∧ GPr (glev H v (demand k L) (capRef Δ s1) S R kp p) H v ⌈(ks + δ) * L * M⌉₊ (fun _ => 1) m
        (fun ω x => ind ((glev H v (demand k L) (capRef Δ s1) S R kp p) ω
          ⌈(ks + δ) * L * M⌉₊ x < m + S)) ≤ ENNReal.ofReal q
  refine ⟨safety H v (demand k L) (capRef Δ s1) S R kp p hv hHm (fun r => by unfold capRef; omega)
    hκ hkp1 hp0 m N hR, ?_⟩
  have hNge : (ks + δ) * L * M ≤ N := Nat.le_ceil _
  have hmM : (m:ℝ) ≤ M := by exact_mod_cast hm
  have hroom : (M:ℝ) * L * δ / 8 ≤ (N:ℝ) - kp * (m+S) := by
    have h1 : (kp:ℝ) * (m+S) ≤ (L*a+1) * (M+S) :=
      mul_le_mul hkpU (by linarith) (by positivity) (by positivity)
    have h2 : 4 ≤ L * δ := by rwa [div_le_iff₀ hδ] at hL4
    have h3 : 8 * (L * a + 1) * S ≤ M * (L * δ) := by
      rwa [div_le_iff₀ (mul_pos hL0 hδ)] at hMa
    have h4 := mul_le_mul_of_nonneg_left h2 hM0.le
    have h5 : (ks + δ) * L * M = (L*a) * M + M * (L*δ) / 2 := by rw [ha]; ring
    nlinarith
  have hroom0 : (0:ℝ) < (N:ℝ) - kp * (m+S) :=
    lt_of_lt_of_le (by positivity) hroom
  have hNk : kp * (m+S) < N := by
    have : (kp:ℝ) * (m+S) < N := by linarith
    exact_mod_cast this
  by_cases hcase : kS < a
  · have hK : demand k L ((S:ℤ) - 1) ≤ kp :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left (by rw [← hkS]; exact hcase.le) hL0.le)
    unfold GPr
    rw [Fintype.sum_unique, one_mul]
    refine le_trans (DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ (fun _ => 0) (fun z => ?_))
      (le_trans (le_of_eq (DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 0 (fun _ _ => rfl)))
        zero_le)
    unfold ind
    refine le_of_eq (ite_eq_right (not_lt.2 ?_))
    exact finished_oblivious H v (demand k L) (capRef Δ s1) S R kp p hκ hkp1 hK m (hist z N)
      (by rw [hist_length]; exact hNk)
  · obtain ⟨h1, h2⟩ := hs1 hcase
    obtain ⟨hc0, hι0, ht0, ht1, htX⟩ := hmain hcase
    have htc : 0 < t * c := mul_pos ht0 hc0
    have ht' : 0 < t * (1-t) := mul_pos ht0 (by linarith)
    have hL2 : -Real.log X / (t * c) ≤ L := by
      have := le_trans (le_max_right _ _) hL
      rwa [ite_eq_right hcase] at this
    have hkap : demand k L ((s1:ℤ) - 1) ≤ kp :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left h1.le hL0.le)
    have hJc : (1 + c) * Real.log (1/p) ≤ (1 - t) * ((kp:ℝ) * J H v (capRef Δ s1) (s1+1)) := by
      rw [hLp, hJ]
      have hJ0 := Jg_nonneg H v s1
      have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil (L * a)) hJ0
      rw [← hkp] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - t by linarith)
      have h5 := mul_le_mul_of_nonneg_right htX hL0.le
      have e : (1 - t) * (L * a * Jg H v s1) = (1 - t) * X1 * L := by rw [hX1]; ring
      linarith
    refine (not_finished_long H v (demand k L) S R kp p hv hHm hκ hkp1 t ht0 ht1 hp0 hp1 Δ m N s1
      hR hs1S.le hkap c ι hι0 le_rfl hJc hNk).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hLp]
    set ε := exp (-(t * c * L)) / (1 - exp (-(t * (1-t) * ((kp:ℝ) * ι)))) with hε
    have hden : 0 < 1 - exp (-(t * (1-t) * ι)) := by
      have := exp_lt_one_iff.2 (show -(t * (1-t) * ι) < 0 by
        have := mul_pos ht' hι0; linarith)
      linarith
    have hden2 : 1 - exp (-(t * (1-t) * ι)) ≤ 1 - exp (-(t * (1-t) * ((kp:ℝ) * ι))) := by
      have : (1:ℝ) ≤ kp := by exact_mod_cast hkp1
      have := exp_le_exp.2 (show -(t * (1-t) * ((kp:ℝ) * ι)) ≤ -(t * (1-t) * ι) by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hι0.le) ht'.le
        linarith)
      linarith
    have hX0 : 0 < X := mul_pos htg0 hden
    have hexp : exp (-(t * c * L)) ≤ X := by
      have : -Real.log X ≤ L * (t * c) := by rwa [div_le_iff₀ htc] at hL2
      calc exp (-(t * c * L)) ≤ exp (Real.log X) :=
            exp_le_exp.2 (by linarith [mul_comm (t*c) L])
        _ = X := exp_log hX0
    have hε1 : ε ≤ target := by
      rw [hε, div_le_iff₀ (lt_of_lt_of_le hden hden2)]
      exact hexp.trans (mul_le_mul_of_nonneg_left hden2 htg0.le)
    have hε0 : 0 ≤ ε := div_nonneg (exp_pos _).le (le_trans hden.le hden2)
    have hcount : ((S + Δ - s1 : ℕ) : ℝ) = S + 1 := by
      have : S + Δ - s1 = S + 1 := by omega
      rw [this]; push_cast; ring
    have hcount2 : ((m + s1 - Δ : ℕ) : ℝ) ≤ M := by
      exact_mod_cast (show m + s1 - Δ ≤ M by omega)
    have hK : (demand k L ((S:ℤ) - 1) : ℝ) ≤ L * (kS + 1) := by
      have h := (Nat.ceil_lt_add_one (mul_nonneg hL0.le hkS0)).le
      show (⌈L * kS⌉₊ : ℝ) ≤ _
      linarith
    have h3 : (demand k L ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - kp * (m+S)) ≤ 8 * (kS+1) / (M * δ) := by
      rw [div_le_div_iff₀ hroom0 (mul_pos hM0 hδ)]
      have h4 := mul_le_mul_of_nonneg_right hK (mul_pos hM0 hδ).le
      have h5 := mul_le_mul_of_nonneg_left hroom (show (0:ℝ) ≤ 8 * (kS+1) by positivity)
      have e : L * (kS+1) * (M * δ) = 8 * (kS+1) * (M * L * δ / 8) := by ring
      exact h4.trans (e.le.trans h5)
    have h6 : ((S + Δ - s1 : ℕ) : ℝ) + ((m + s1 - Δ : ℕ) : ℝ) * ε ≤ (S+1) + M * target := by
      rw [hcount]
      exact add_le_add le_rfl (mul_le_mul hcount2 hε1 hε0 (Nat.cast_nonneg _))
    refine (mul_le_mul h3 h6 (by positivity) (by positivity)).trans ?_
    have h7 : 8 * (kS+1) / (M * δ) * ((S+1) + M * target)
        = 8 * (kS+1) * (S+1) / (M * δ) + q/2 := by
      rw [htg]; field_simp; ring
    have h8 : 8 * (kS+1) * (S+1) / (M * δ) ≤ q/2 := by
      rw [div_le_iff₀ (mul_pos hM0 hδ)]
      have := (div_le_iff₀ (mul_pos hδ hq)).1 hMb
      nlinarith
    linarith

/-- **One controller for every size.** -/
theorem all_sizes (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ lv : Unit → ℕ → (ℕ → ℝ) → ℕ,
      (∀ ω i, Measurable (lv ω i))
      ∧ (∀ ω n (x x' : ℕ → ℝ), (∀ i < n, x' i = x i) → lv ω n x' = lv ω n x)
      ∧ (∀ ω i x, lv ω i x ≤ lv ω (i+1) x) ∧ ∀ m : ℕ,
        (∀ N, GPr lv H v N (fun _ => 1) m
            (fun ω x => ind (GViolated lv N (demand k L) S m ω x)) ≤ ENNReal.ofReal (exp (-L)))
        ∧ GPr lv H v ⌈(kstarG H v k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ (fun _ => 1) m
            (fun ω x => ind (lv ω ⌈(kstarG H v k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ x < m + S))
          ≤ ENNReal.ofReal q := by
  classical
  obtain ⟨L0, M0, h⟩ := upper_params H v k S hS hv hHm hHz hkm hkz δ q hδ hq
  refine ⟨max L0 1, M0, fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hL)
  obtain ⟨kp, s1, Δ, hkp, hsΔ, U⟩ := h L (le_trans (le_max_left _ _) hL)
  set p := exp (-L) with hp
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := exp_lt_one_iff.2 (by linarith)
  have hρ : ∀ r < 0, capRef Δ s1 r < 0 := fun r hr => by unfold capRef; omega
  set κ := demand k L with hκd
  have hκ : Monotone κ := demand_mono hkm hL0.le
  set lv : Unit → ℕ → (ℕ → ℝ) → ℕ :=
    fun ω n z => glev H v κ (capRef Δ s1) S (n+1) kp p ω n z with hlv
  -- `lv` agrees with the controller of range `M` at early steps
  have agree : ∀ (M n : ℕ) (z : ℕ → ℝ), n + 1 ≤ M →
      lv () n z = glev H v κ (capRef Δ s1) S M kp p () n z := fun M n z hn =>
    congrArg St.j (st_range H v κ (capRef Δ s1) S kp p hHz hρ hp0 hp1 _ M (hist z n)
      (by rw [hist_length]) (by rw [hist_length]; exact hn))
  have hviol : ∀ (M N m : ℕ) (z : ℕ → ℝ), N + 1 ≤ M →
      (GViolated lv N κ S m () z ↔ GViolated (glev H v κ (capRef Δ s1) S M kp p) N κ S m () z) := by
    intro M N m z hM
    have hf := agree M N z hM
    have hd : ∀ j, cdwell (fun i => lv () i z) N j
        = cdwell (fun i => glev H v κ (capRef Δ s1) S M kp p () i z) N j := by
      intro j
      unfold DiscreteLowerBound.cdwell
      congr 1
      refine filter_congr (fun i hi => ?_)
      have := mem_range.1 hi
      beta_reduce
      rw [agree M i z (by omega)]
    unfold DiscreteLowerBound.GViolated
    rw [hf]
    simp only [hd]
  have hPr : ∀ (M N m : ℕ) (f f' : Unit → (ℕ → ℝ) → ℝ≥0∞), N + 1 ≤ M →
      (∀ z, f () z = f' () z) →
      GPr lv H v N (fun _ => 1) m f
        = GPr (glev H v κ (capRef Δ s1) S M kp p) H v N (fun _ => 1) m f' := by
    intro M N m f f' hM hf
    unfold GPr
    rw [Fintype.sum_unique, Fintype.sum_unique]
    congr 1
    exact GEx_congr H v lv _ m _ _ hf N 0 0 (fun i hi z' => agree M i z' (by omega))
  refine ⟨lv, fun ω i => measurable_glev _ _ _ _ _ _ _ _ _ _, ?_, ?_,
    fun m => ⟨fun N => ?_, ?_⟩⟩
  · intro ω n x x' hx
    exact glev_causal _ _ _ _ _ _ _ _ _ _ _ _ hx
  · intro ω i x
    cases ω
    rw [agree (i+2) i x (by omega), agree (i+2) (i+1) x le_rfl]
    exact glev_mono _ _ _ _ _ _ _ _ _ _ _
  · set M := max m (N+1) with hM
    rw [hPr M N m _ (fun ω x => ind (GViolated (glev H v κ (capRef Δ s1) S M kp p) N κ S m ω x))
      (le_max_right _ _) (fun z => by rw [propext (hviol M N m z (le_max_right _ _))])]
    exact safety H v κ (capRef Δ s1) S M kp p hv hHm (fun r => by unfold capRef; omega)
      hκ hkp hp0 m N (le_max_left _ _)
  · set n := m + M0 with hn
    set N := ⌈(kstarG H v k S hS + δ) * L * (n:ℝ)⌉₊ with hN
    set R := max m (N+1) with hR
    have h1 := (U n (by omega) m (by omega) R (le_max_left _ _)).2
    rw [← hN] at h1
    rw [hPr R N m _ (fun ω x => ind (glev H v κ (capRef Δ s1) S R kp p ω N x < m + S))
      (le_max_right _ _) (fun z => by
        change ind (lv () N z < m + S) = ind (glev H v κ (capRef Δ s1) S R kp p () N z < m + S)
        rw [agree R N z (le_max_right _ _)])]
    exact h1

/-- **Minimax at every size.** -/
theorem minimax_all_sizes (δ q q' : ℝ) (hδ : 0 < δ) (hq : 0 < q) (hq' : q' < 1) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ lv : Unit → ℕ → (ℕ → ℝ) → ℕ,
      (∀ ω i, Measurable (lv ω i))
      ∧ (∀ ω n (x x' : ℕ → ℝ), (∀ i < n, x' i = x i) → lv ω n x' = lv ω n x)
      ∧ (∀ ω i x, lv ω i x ≤ lv ω (i+1) x) ∧ ∀ m : ℕ,
        (∀ N, GPr lv H v N (fun _ => 1) m
            (fun ω x => ind (GViolated lv N (demand k L) S m ω x)) ≤ ENNReal.ofReal (exp (-L)))
        ∧ GPr lv H v ⌈(kstarG H v k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ (fun _ => 1) m
            (fun ω x => ind (lv ω ⌈(kstarG H v k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ x < m + S))
          ≤ ENNReal.ofReal q
        ∧ ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ≥0∞) (_ : ∑ ω, μ ω = 1)
          (other : Ω → ℕ → (ℕ → ℝ) → ℕ) (_ : ∀ ω i, Measurable (other ω i))
          (_ : ∀ ω n (x x' : ℕ → ℝ), (∀ i < n, x' i = x i) → other ω n x' = other ω n x)
          (_ : ∀ ω i x, other ω i x ≤ other ω (i+1) x) (N : ℕ),
          (∀ m' ≤ m, GPr other H v N μ m'
              (fun ω x => ind (GViolated other N (demand k L) S m' ω x)) ≤ ENNReal.ofReal (exp (-L))) →
          ENNReal.ofReal (1 - q') ≤ GPr other H v N μ m (fun ω x => ind (m + S ≤ other ω N x)) →
          (kstarG H v k S hS - δ) * L * m ≤ N := by
  obtain ⟨L0, M0, h⟩ := all_sizes H v k S hS hv hHm hHz hkm hkz δ q hδ hq
  obtain ⟨L1, hl⟩ := sharp_lower H v k S hS hv hHm hHz hkm hkz δ q' hδ hq'
  refine ⟨max L0 L1, M0, fun L hL => ?_⟩
  obtain ⟨lv, h1, h2, h3, h4⟩ := h L (le_trans (le_max_left _ _) hL)
  refine ⟨lv, h1, h2, h3, fun m => ⟨(h4 m).1, (h4 m).2, ?_⟩⟩
  intro Ω _ μ hμ other om oc omono N hs hd
  exact hl L (le_trans (le_max_right _ _) hL) Ω μ hμ other om oc omono m N hs hd

end Main

end GaussianAllSizes
