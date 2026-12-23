import PriceOfLearning.CountingSharpPrice

/-!
# One controller for all sizes, Bernoulli sensor

The controller is not told the range of sizes. It knows `L = log (1/p)`, `δ` and `q`. Completion is in probability.
-/

open Finset Real
open DiscreteLowerBound (Ex Pr Exp Violated dwell final cdwell info1)
open CountingController CountingSharpPrice

namespace CountingAllSizes

section Range

variable (θ : ℤ → ℝ) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S k : ℕ) (p : ℝ)
variable (hθz : ∀ r < 0, θ r = 0) (hρ : ∀ r < 0, ρ r < 0) (hp : 0 < p) (hp1 : p < 1)
include hθz hρ hp hp1

/-- One step leaves every type above the current level unexcluded. -/
lemma above_step (s : St) (b : Bool) (a : ℕ) (ha : s.j < a) (hL : s.Lr a ≤ 1) (hL0 : 0 ≤ s.Lr a)
    (hx : ¬ s.x a) (M : ℕ) :
    (step θ κ ρ S M k p s b).Lr a ≤ 1 ∧ 0 ≤ (step θ κ ρ S M k p s b).Lr a ∧
      ¬ (step θ κ ρ S M k p s b).x a := by
  have hr : (s.j:ℤ) - a < 0 := by omega
  have h1 : θ ((s.j:ℤ) - a) = 0 := hθz _ hr
  have h2 : θ (ρ ((s.j:ℤ) - a)) = 0 := hθz _ (hρ _ hr)
  set f := lik θ (ρ ((s.j:ℤ) - a)) b / lik θ ((s.j:ℤ) - a) b with hf
  have hf1 : 0 ≤ f ∧ f ≤ 1 := by
    rw [hf]; unfold lik; rw [h1, h2]; cases b <;> norm_num
  have hL' : s.Lr a * f ≤ 1 := by
    have := mul_le_mul hL hf1.2 hf1.1 zero_le_one
    linarith
  have hx' : ¬ (s.x a ∨ 1 / p ≤ s.Lr a * f) := by
    rintro (h | h)
    · exact hx h
    have : 1 < 1 / p := by rw [lt_div_iff₀ hp]; linarith
    linarith
  unfold step; dsimp only
  split_ifs <;> exact ⟨hL', mul_nonneg hL0 hf1.1, hx'⟩

lemma above_unexcluded (M : ℕ) (l : List Bool) (a : ℕ)
    (ha : (st θ κ ρ S M k p l).j < a) :
    (st θ κ ρ S M k p l).Lr a ≤ 1 ∧ 0 ≤ (st θ κ ρ S M k p l).Lr a ∧
      ¬ (st θ κ ρ S M k p l).x a := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨le_rfl, zero_le_one, id⟩
  | append_singleton l b ih =>
    have hm : (st θ κ ρ S M k p l).j ≤ (st θ κ ρ S M k p (l ++ [b])).j :=
      lev_mono θ κ ρ S M k p () l [b]
    have h := ih (lt_of_le_of_lt hm ha)
    rw [st_append]
    exact above_step θ κ ρ S k p hθz hρ hp hp1 _ b a (lt_of_le_of_lt hm ha) h.1 h.2.1 h.2.2 M

omit hθz hρ hp hp1 in
lemma level_le (M : ℕ) (l : List Bool) : (st θ κ ρ S M k p l).j ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton]
    rcases st_step θ κ ρ S M k p l b with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega

/-- The range is irrelevant once it exceeds the length of the history. -/
lemma st_range (M M' : ℕ) (l : List Bool) (h : l.length + 1 ≤ M) (h' : l.length + 1 ≤ M') :
    st θ κ ρ S M k p l = st θ κ ρ S M' k p l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton] at h h'
    have e := ih (by omega) (by omega)
    rw [st_append, st_append, ← e]
    set s := st θ κ ρ S M k p l with hs
    have hj : s.j ≤ l.length := level_le θ κ ρ S k p M l
    have hfree := above_unexcluded θ κ ρ S k p hθz hρ hp hp1 M l (s.j + 1) (Nat.lt_succ_self _)
    rw [← hs] at hfree
    have h3 := above_step θ κ ρ S k p hθz hρ hp hp1 s b (s.j + 1) (Nat.lt_succ_self _)
      hfree.1 hfree.2.1 hfree.2.2 M
    have hx : ¬ (s.x (s.j+1) ∨ 1 / p ≤ s.Lr (s.j+1)
        * (lik θ (ρ ((s.j:ℤ) - (s.j+1 : ℕ))) b / lik θ ((s.j:ℤ) - (s.j+1 : ℕ)) b)) := by
      have h4 := h3.2.2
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
    rw [htau (fun a => s.x a ∨ 1 / p ≤ s.Lr a
      * (lik θ (ρ ((s.j:ℤ) - a)) b / lik θ ((s.j:ℤ) - a) b)) hx]

end Range

/-- `Ex` sees the controller only on histories shorter than the horizon. -/
lemma Ex_congr (θ : ℤ → ℝ) (lv lv' : Unit → List Bool → ℕ) (m : ℕ) (f f' : List Bool → ℝ) :
    ∀ n l, (∀ l' : List Bool, l'.length ≤ l.length + n → lv () l' = lv' () l') →
      (∀ o : List Bool, o.length = l.length + n → f o = f' o) →
      Ex lv θ () m n l f = Ex lv' θ () m n l f' := by
  intro n
  induction n with
  | zero => intro l _ hf; exact hf l rfl
  | succ n ih =>
    intro l hlv hf
    have h : ∀ b, Ex lv θ () m n (l ++ [b]) f = Ex lv' θ () m n (l ++ [b]) f' := fun b =>
      ih _ (fun l' hl' => hlv l' (by simp at hl'; omega))
        (fun o ho => hf o (by rw [ho]; simp; omega))
    show θ _ * Ex _ _ _ _ _ _ _ + _ * Ex _ _ _ _ _ _ _ = θ _ * _ + _ * _
    rw [h, h, hlv l (by omega)]

section Main

variable (θ : ℤ → ℝ) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S)
variable (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
variable (hθz : ∀ r < 0, θ r = 0) (hkm : Monotone k) (hkz : ∀ r < 0, k r = 0)
include hθ0 hθ1 hθm hθz hkm hkz

set_option maxHeartbeats 2000000 in
/-- Attainment with the controller's parameters chosen **before** the range `M`. -/
theorem upper_params (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ kp s1 Δ : ℕ, 1 ≤ kp ∧ s1 < Δ ∧ ∀ M ≥ M0, ∀ m ≤ M, ∀ R : ℕ, m ≤ R →
      (fun lv : Unit → List Bool → ℕ =>
        
        Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * M⌉₊ m
            (Violated lv ⌈(kstar θ k S hS + δ) * L * M⌉₊ (demand k L) S m) ≤ Real.exp (-L)
        ∧ Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * M⌉₊ m
            (fun ω o => final lv ⌈(kstar θ k S hS + δ) * L * M⌉₊ ω o < m + S) ≤ q)
      (lev θ (demand k L) (capRef Δ s1) S R kp (Real.exp (-L))) := by
  classical
  set ks := kstar θ k S hS with hks
  have hks0 : 0 ≤ ks := kstar_nonneg θ k S hS hkm hkz (Jc_nonneg θ hθ0 hθ1)
  set a := ks + δ/2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set kS := k ((S:ℤ) - 1) with hkS
  have hkS0 : 0 ≤ kS := k_nonneg k hkm hkz _
  -- the data of the exclusion level, when needed
  have hdata : ∃ s1 < S, ¬ kS < a → k ((s1:ℤ) - 1) < a ∧ 1 < a * Jc θ s1 := by
    by_cases h : kS < a
    · exact ⟨0, hS, fun h' => absurd h h'⟩
    · obtain ⟨s1, h1, h2⟩ := (above θ k S hS hθ0 hθ1 hθm hθz hkm hkz a
        (by rw [ha, ← hks]; linarith)).resolve_left h
      exact ⟨s1, h1, fun _ => h2⟩
  obtain ⟨s1, hs1S, hs1⟩ := hdata
  set Δ := s1 + 1 with hΔ
  set c := (a * Jc θ s1 - 1) / 2 with hc
  set ι := info θ (capRef Δ s1) s1 with hι
  have hinfo : ∀ t : ℕ, t ≤ s1 → info θ (capRef Δ s1) t = info1 θ t / 2 := by
    intro t ht
    have h1 : θ (capRef Δ s1 t) = 0 := hθz _ (by unfold capRef; omega)
    have h2 : 0 < 1 - θ t := by linarith [hθ1 t]
    unfold info bc info1
    rw [h1, mul_zero, Real.sqrt_zero, zero_add, sub_zero, mul_one, Real.log_sqrt h2.le]
    ring
  have hJ : J θ (capRef Δ s1) (s1+1) = Jc θ s1 / 2 := by
    unfold J Jc
    rw [sum_div]
    exact sum_congr rfl (fun t ht => hinfo t (Nat.lt_succ_iff.1 (mem_range.1 ht)))
  have hmain : ¬ kS < a → 0 < c ∧ 0 < ι := by
    intro h
    obtain ⟨-, h2⟩ := hs1 h
    refine ⟨by rw [hc]; linarith, ?_⟩
    have hJpos : 0 < Jc θ s1 := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos ha0.le (not_lt.1 hn)
      linarith
    have hθs : 0 < θ s1 := by
      rcases (hθ0 (s1:ℤ)).lt_or_eq with h | h
      · exact h
      exfalso
      have : Jc θ s1 = 0 := by
        refine sum_eq_zero (fun r hr => ?_)
        have hr' : θ r = 0 := le_antisymm
          (h ▸ hθm (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr))) (hθ0 _)
        simp [info1, hr']
      linarith
    have h3 : 0 < info1 θ s1 := by
      unfold info1
      have := Real.log_neg (show 0 < 1 - θ s1 by linarith [hθ1 s1])
        (show 1 - θ s1 < 1 by linarith)
      linarith
    rw [hι, hinfo s1 le_rfl]; linarith
  -- thresholds
  set target := q * δ / (16 * (kS + 1)) with htg
  have htg0 : 0 < target := by rw [htg]; positivity
  set X := target * (1 - Real.exp (-ι)) with hX
  refine ⟨max (max 1 (4/δ)) (if kS < a then 1 else -Real.log X / c),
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
  set p := Real.exp (-L) with hp
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hLp : Real.log (1/p) = L := by
    rw [hp, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hκ := demand_mono hkm hL0.le
  show Pr (fun _ => 1) (lev θ (demand k L) (capRef Δ s1) S R kp p) θ ⌈(ks + δ) * L * M⌉₊ m
        (Violated (lev θ (demand k L) (capRef Δ s1) S R kp p) ⌈(ks + δ) * L * M⌉₊ (demand k L) S m)
        ≤ p ∧ Pr (fun _ => 1) (lev θ (demand k L) (capRef Δ s1) S R kp p) θ ⌈(ks + δ) * L * M⌉₊ m
        (fun ω o => final (lev θ (demand k L) (capRef Δ s1) S R kp p) ⌈(ks + δ) * L * M⌉₊ ω o < m + S)
        ≤ q
  refine ⟨safety θ (demand k L) (capRef Δ s1) S R kp p hθ0 hθ1 hκ hkp1 hp0 hp1 m N hR, ?_⟩
  -- room left after the paced part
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
    rw [Pr_eq]
    refine le_trans (Ex_le θ (demand k L) (capRef Δ s1) S R kp p m hθ0 hθ1 _ (fun _ => 0) N []
      (fun o ho => ?_)) (le_trans (le_of_eq (Ex_one _ _ _ _ _ _ _ m N 0 [])) hq.le)
    have hoN : o.length = N := by simpa using ho
    rw [if_neg]
    rw [final_eq θ (demand k L) (capRef Δ s1) S R kp p N o hoN, not_lt]
    exact finished_oblivious θ (demand k L) (capRef Δ s1) S R kp p hκ hkp1 hK m o (by omega)
  · obtain ⟨h1, h2⟩ := hs1 hcase
    obtain ⟨hc0, hι0⟩ := hmain hcase
    have hL2 : -Real.log X / c ≤ L := by
      have := le_trans (le_max_right _ _) hL
      rwa [if_neg hcase] at this
    have hkap : demand k L ((s1:ℤ) - 1) ≤ kp :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left h1.le hL0.le)
    have hJc : (1/2 + c) * Real.log (1/p) ≤ kp * J θ (capRef Δ s1) (s1+1) := by
      rw [hLp, hJ, hc]
      have hJ0 := Jc_nonneg θ hθ0 hθ1 s1
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (L * a)) (div_nonneg hJ0 zero_le_two)
      rw [← hkp] at this
      nlinarith
    refine (not_finished_long θ (demand k L) S R kp p hθ0 hθ1 hθm hκ hkp1 hp0 hp1 Δ m N s1 hR
      hs1S.le hkap c ι hι0 le_rfl hJc hNk).trans ?_
    rw [hLp]
    set ε := Real.exp (-(c * L)) / (1 - Real.exp (-((kp:ℝ) * ι))) with hε
    have hden : 0 < 1 - Real.exp (-ι) := by
      have := Real.exp_lt_one_iff.2 (show -ι < 0 by linarith); linarith
    have hden2 : 1 - Real.exp (-ι) ≤ 1 - Real.exp (-((kp:ℝ) * ι)) := by
      have : (1:ℝ) ≤ kp := by exact_mod_cast hkp1
      have := Real.exp_le_exp.2 (show -((kp:ℝ) * ι) ≤ -ι by
        have := mul_le_mul_of_nonneg_right this hι0.le; linarith)
      linarith
    have hX0 : 0 < X := mul_pos htg0 hden
    have hexp : Real.exp (-(c * L)) ≤ X := by
      have : -Real.log X ≤ L * c := by rwa [div_le_iff₀ hc0] at hL2
      calc Real.exp (-(c * L)) ≤ Real.exp (Real.log X) :=
            Real.exp_le_exp.2 (by linarith [mul_comm c L])
        _ = X := Real.exp_log hX0
    have hε1 : ε ≤ target := by
      rw [hε, div_le_iff₀ (lt_of_lt_of_le hden hden2)]
      exact hexp.trans (mul_le_mul_of_nonneg_left hden2 htg0.le)
    have hε0 : 0 ≤ ε := div_nonneg (Real.exp_pos _).le (le_trans hden.le hden2)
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
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ lv : Unit → List Bool → ℕ,
      (∀ ω l t, lv ω l ≤ lv ω (l ++ t)) ∧ ∀ m : ℕ,
        (∀ N, Pr (fun _ => 1) lv θ N m (Violated lv N (demand k L) S m) ≤ Real.exp (-L))
        ∧ Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ m
            (fun ω o => final lv ⌈(kstar θ k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ ω o < m + S)
          ≤ q := by
  classical
  obtain ⟨L0, M0, h⟩ := upper_params θ k S hS hθ0 hθ1 hθm hθz hkm hkz δ q hδ hq
  refine ⟨max L0 1, M0, fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hL)
  obtain ⟨kp, s1, Δ, hkp, hsΔ, H⟩ := h L (le_trans (le_max_left _ _) hL)
  set p := Real.exp (-L) with hp
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hρ : ∀ r < 0, capRef Δ s1 r < 0 := fun r hr => by unfold capRef; omega
  set κ := demand k L with hκd
  have hκ : Monotone κ := demand_mono hkm hL0.le
  set lv : Unit → List Bool → ℕ :=
    fun ω l => lev θ κ (capRef Δ s1) S (l.length+1) kp p ω l with hlv
  -- `lv` agrees with the controller of range `M` on short histories
  have agree : ∀ (M : ℕ) (l : List Bool), l.length + 1 ≤ M →
      lv () l = lev θ κ (capRef Δ s1) S M kp p () l := fun M l hl =>
    congrArg St.j (st_range θ κ (capRef Δ s1) S kp p hθz hρ hp0 hp1 _ M l le_rfl hl)
  have hviol : ∀ (M N m : ℕ) (o : List Bool), N + 1 ≤ M → o.length = N →
      (Violated lv N κ S m () o ↔ Violated (lev θ κ (capRef Δ s1) S M kp p) N κ S m () o) ∧
      final lv N () o = final (lev θ κ (capRef Δ s1) S M kp p) N () o := by
    intro M N m o hM ho
    have hf : final lv N () o = final (lev θ κ (capRef Δ s1) S M kp p) N () o :=
      agree M _ (by simp; omega)
    have hd : ∀ j, dwell lv N () j o = dwell (lev θ κ (capRef Δ s1) S M kp p) N () j o := by
      intro j
      unfold DiscreteLowerBound.dwell DiscreteLowerBound.cdwell
      congr 1
      refine filter_congr (fun i hi => ?_)
      have := mem_range.1 hi
      dsimp only
      rw [agree M (o.take i) (by simp; omega)]
    refine ⟨?_, hf⟩
    unfold DiscreteLowerBound.Violated
    rw [hf]
    simp only [hd]
  have hPr : ∀ (M N m : ℕ) (A A' : Unit → List Bool → Prop), N + 1 ≤ M →
      (∀ o : List Bool, o.length = N → (A () o ↔ A' () o)) →
      Pr (fun _ => 1) lv θ N m A = Pr (fun _ => 1) (lev θ κ (capRef Δ s1) S M kp p) θ N m A' := by
    intro M N m A A' hM hA
    unfold DiscreteLowerBound.Pr DiscreteLowerBound.Exp
    rw [Fintype.sum_unique, Fintype.sum_unique]
    congr 1
    refine Ex_congr θ lv _ m _ _ N [] (fun l' hl' => agree M l' (by simp at hl'; omega))
      (fun o ho => ?_)
    have ho' : o.length = N := by simpa using ho
    by_cases h : A () o
    · exact (if_pos h).trans (if_pos ((hA o ho').1 h)).symm
    · exact (if_neg h).trans (if_neg (fun h' => h ((hA o ho').2 h'))).symm
  refine ⟨lv, ?_, fun m => ⟨fun N => ?_, ?_⟩⟩
  · intro ω l t
    have h1 := agree ((l ++ t).length + 1) l (by simp)
    have h2 := agree ((l ++ t).length + 1) (l ++ t) le_rfl
    cases ω
    rw [h1, h2]
    exact lev_mono _ _ _ _ _ _ _ _ _ _
  · set M := max m (N+1) with hM
    rw [hPr M N m _ _ (le_max_right _ _) (fun o ho => (hviol M N m o (le_max_right _ _) ho).1)]
    exact safety θ κ (capRef Δ s1) S M kp p hθ0 hθ1 hκ hkp hp0 hp1 m N (le_max_left _ _)
  · set n := m + M0 with hn
    set N := ⌈(kstar θ k S hS + δ) * L * (n:ℝ)⌉₊ with hN
    -- the bound holds for every range `≥ m`; take it large enough to agree with `lv`
    set R := max m (N+1) with hR
    have h1 := (H n (by omega) m (by omega) R (le_max_left _ _)).2
    rw [← hN] at h1
    rw [hPr R N m _ (fun ω o => final (lev θ κ (capRef Δ s1) S R kp p) N ω o < m + S)
      (le_max_right _ _) (fun o ho => by rw [(hviol R N m o (le_max_right _ _) ho).2])]
    exact h1

/-- **Minimax at every size.** -/
theorem minimax_all_sizes (δ q q' : ℝ) (hδ : 0 < δ) (hq : 0 < q) (hq' : q' < 1) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ lv : Unit → List Bool → ℕ,
      (∀ ω l t, lv ω l ≤ lv ω (l ++ t)) ∧ ∀ m : ℕ,
        (∀ N, Pr (fun _ => 1) lv θ N m (Violated lv N (demand k L) S m) ≤ Real.exp (-L))
        ∧ Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ m
            (fun ω o => final lv ⌈(kstar θ k S hS + δ) * L * ((m + M0 : ℕ) : ℝ)⌉₊ ω o < m + S)
          ≤ q
        ∧ ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (_ : ∀ ω, 0 ≤ μ ω)
          (other : Ω → List Bool → ℕ) (_ : ∀ ω l t, other ω l ≤ other ω (l ++ t)) (N : ℕ),
          (∀ m' ≤ m, Pr μ other θ N m' (Violated other N (demand k L) S m') ≤ Real.exp (-L)) →
          1 - q' ≤ Pr μ other θ N m (fun ω o => m + S ≤ final other N ω o) →
          (kstar θ k S hS - δ) * L * m ≤ N := by
  obtain ⟨L0, M0, h⟩ := all_sizes θ k S hS hθ0 hθ1 hθm hθz hkm hkz δ q hδ hq
  obtain ⟨L1, hl⟩ := sharp_lower θ k S hS hθ0 hθ1 hθm hθz hkm hkz δ q' hδ hq'
  refine ⟨max L0 L1, M0, fun L hL => ?_⟩
  obtain ⟨lv, h1, h2⟩ := h L (le_trans (le_max_left _ _) hL)
  refine ⟨lv, h1, fun m => ⟨(h2 m).1, (h2 m).2, ?_⟩⟩
  intro Ω _ μ hμ other hm N hs hd
  exact hl L (le_trans (le_max_right _ _) hL) Ω μ hμ other hm m N hs hd

end Main

end CountingAllSizes
