import PriceOfLearning.CountingController

/-!
# Sharp price on a fixed grid, Bernoulli sensor

`θ` and `k` are nondecreasing and vanish below relative level `0`; `S ≥ 1` is fixed; `p = exp (-L)`; the demand is
`⌈L * k r⌉` steps. The price is `kstar = max_{s<S} min (k s) (1 / Jc s)`. `sharp_upper` needs the range `M` to be
known and large; `sharp_lower` holds for every `M`.
-/

open Finset Real
open DiscreteLowerBound (Ex Pr Exp Violated dwell final cdwell info1)
open CountingController

namespace CountingSharpPrice

section Controller

variable (θ : ℤ → ℝ) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S M k : ℕ) (p : ℝ)

local notation "ST" => st θ κ ρ S M k p
local notation "T" => tau κ S M k
local notation "LEV" => lev θ κ ρ S M k p
local notation "DW" => dw θ κ ρ S M k p

/-- A level held longer than the pace was held at exactly `k` steps at some earlier time. -/
lemma long_visit (hκ : Monotone κ) (hk : 1 ≤ k) (j : ℕ) (l : List Bool) (h : k < DW l j) :
    ∃ n ≤ l.length, (ST (l.take n)).j = j ∧ (ST (l.take n)).c = k := by
  induction l using List.reverseRecOn with
  | nil => simp [dw, cdwell] at h
  | append_singleton l b ih =>
    by_cases h' : k < DW l j
    · obtain ⟨n, hn, h1⟩ := ih h'
      refine ⟨n, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hn]
    · rw [dw_append] at h
      split_ifs at h with hj
      · have I := inv θ κ ρ S M k p hκ hk l
        have e : DW l j = k := by omega
        refine ⟨l.length, by simp, ?_⟩
        rw [List.take_left]
        exact ⟨hj, by rw [I.cur, hj, e]⟩
      · omega

/-- While held after `k` steps, an unexcluded type has relative position at least `s1`. -/
lemma long_visit_type (hκ : Monotone κ) (hk : 1 ≤ k) (s1 : ℕ) (hkap : κ ((s1:ℤ) - 1) ≤ k)
    (l : List Bool) (hc : (ST l).c = k) : mhat M (ST l).x + s1 ≤ (ST l).j := by
  by_contra h
  have I := inv θ κ ρ S M k p hκ hk l
  have h1 := I.lt
  have h2 : T (ST l).x (ST l).j ≤ k := by
    refine max_le le_rfl (le_trans (hκ ?_) hkap)
    refine le_trans (min_le_left _ _) ?_
    omega
  omega

/-- **Completion, pathwise, with the improved count**: only levels held longer than `k` cost. -/
theorem finished_long (hκ : Monotone κ) (hk : 1 ≤ k) (m : ℕ) (o : List Bool)
    (h : k * (m+S) + κ ((S:ℤ) - 1) * ((range (m+S)).filter (fun j => k < DW o j)).card
      < o.length) : m + S ≤ (ST o).j := by
  by_contra hlt
  rw [not_le] at hlt
  have I := inv θ κ ρ S M k p hκ hk o
  set K := κ ((S:ℤ) - 1) with hK
  have hT : ∀ x j, T x j ≤ k + K := fun x j =>
    max_le (Nat.le_add_right _ _) (le_trans (hκ (min_le_right _ _)) (Nat.le_add_left _ _))
  have hpast : ∀ j ∈ range (ST o).j, DW o j ≤ k + K * (if k < DW o j then 1 else 0) := by
    intro j hj
    obtain ⟨n, -, h1, -, -⟩ := I.past j (mem_range.1 hj)
    have := h1.trans (hT _ _)
    split_ifs <;> omega
  have hcur : (ST o).c ≤ k + K * (if k < DW o (ST o).j then 1 else 0) := by
    have h1 := I.lt
    have h2 := I.cur
    have := hT (ST o).x (ST o).j
    split_ifs <;> omega
  have h1 : o.length ≤ ∑ j ∈ range ((ST o).j + 1), (k + K * (if k < DW o j then 1 else 0)) := by
    rw [sum_range_succ]
    have := sum_le_sum hpast
    have := I.len
    omega
  have h2 : ∑ j ∈ range ((ST o).j + 1), (k + K * (if k < DW o j then 1 else 0))
      ≤ ∑ j ∈ range (m+S), (k + K * (if k < DW o j then 1 else 0)) :=
    sum_le_sum_of_subset (range_mono hlt)
  have h3 : ∑ j ∈ range (m+S), (k + K * (if k < DW o j then 1 else 0))
      = k * (m+S) + K * ((range (m+S)).filter (fun j => k < DW o j)).card := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, card_filter, mul_comm k]
  omega

/-- A pace above every demand finishes surely. -/
theorem finished_oblivious (hκ : Monotone κ) (hk : 1 ≤ k) (hK : κ ((S:ℤ) - 1) ≤ k) (m : ℕ)
    (o : List Bool) (h : k * (m+S) < o.length) : m + S ≤ (ST o).j := by
  refine finished_long θ κ ρ S M k p hκ hk m o ?_
  have : (range (m+S)).filter (fun j => k < DW o j) = ∅ := by
    refine filter_eq_empty_iff.2 (fun j _ hj => ?_)
    obtain ⟨n, -, h1, h2⟩ := long_visit θ κ ρ S M k p hκ hk j o hj
    have I := inv θ κ ρ S M k p hκ hk (o.take n)
    have h3 := I.lt
    have h4 : T (ST (o.take n)).x (ST (o.take n)).j ≤ k :=
      max_le le_rfl (le_trans (hκ (min_le_right _ _)) hK)
    omega
  rw [this, card_empty, mul_zero, add_zero]; exact h

end Controller

section Prob

variable (θ : ℤ → ℝ) (κ : ℤ → ℕ) (S M k : ℕ) (p : ℝ)

local notation "STc" Δ:max s1:max => st θ κ (capRef Δ s1) S M k p
local notation "LEVc" Δ:max s1:max => lev θ κ (capRef Δ s1) S M k p
local notation "DWc" Δ:max s1:max => dw θ κ (capRef Δ s1) S M k p

/-- Probability that a level well below the truth is held longer than the pace. -/
theorem long_prob (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (Δ m j N s1 : ℕ) (hm : m ≤ M)
    (hj : j + Δ < m + s1) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ k * J θ (capRef Δ s1) (s1+1)) :
    Ex (LEVc Δ s1) θ () m N [] (fun o => if k < (DWc Δ s1) o j then 1 else 0)
      ≤ Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))) := by
  classical
  set L := Real.log (1/p) with hL
  set q := Real.exp (-(k * ι)) with hq
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hk0 hι; linarith)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  set A := range (j + 1 - s1) with hA
  have hmem : ∀ a ∈ A, a + s1 ≤ j := fun a ha => by rw [hA, mem_range] at ha; omega
  set E : ℕ → List Bool → ℝ := fun a o =>
    if ∃ n ≤ o.length, ((STc Δ s1) (o.take n)).j ≤ j ∧ ¬ ((STc Δ s1) (o.take n)).x a
      ∧ (k:ℝ) * J θ (capRef Δ s1) (j - a + 1) ≤ ((STc Δ s1) (o.take n)).acc a then 1 else 0 with hE
  have hE0 : ∀ a o, 0 ≤ E a o := fun a o => by simp only [hE]; split_ifs <;> norm_num
  have h1 : Ex (LEVc Δ s1) θ () m N [] (fun o => if k < (DWc Δ s1) o j then 1 else 0)
      ≤ ∑ a ∈ A, Ex (LEVc Δ s1) θ () m N [] (E a) := by
    rw [← Ex_sum]
    refine Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ _ N [] (fun o _ => ?_)
    split_ifs with h
    swap
    · exact sum_nonneg (fun a _ => hE0 a o)
    obtain ⟨n, hn, hjn, hcn⟩ := long_visit θ κ (capRef Δ s1) S M k p hκ hk j o h
    have hty := long_visit_type θ κ (capRef Δ s1) S M k p hκ hk s1 hkap _ hcn
    rw [hjn] at hty
    set a := mhat M ((STc Δ s1) (o.take n)).x with ha
    have haA : a ∈ A := by rw [hA, mem_range]; omega
    have ham : a < M := by omega
    have hx : ¬ ((STc Δ s1) (o.take n)).x a := by
      have hspec : ¬ ((STc Δ s1) (o.take n)).x a ∨ a = M := by
        rw [ha]
        exact Nat.find_spec (p := fun b => ¬ ((STc Δ s1) (o.take n)).x b ∨ b = M) ⟨M, Or.inr rfl⟩
      exact hspec.resolve_right (ne_of_lt ham)
    have hacc : (k:ℝ) * J θ (capRef Δ s1) (j - a + 1) ≤ ((STc Δ s1) (o.take n)).acc a := by
      have hi := info_nonneg θ (capRef Δ s1) hθ0 hθ1
      have hbase := acc_level θ κ (capRef Δ s1) S M k p hθ0 hθ1 hκ hk a j (by omega) _ hjn
      have hge := acc_ge θ κ (capRef Δ s1) S M k p hκ hk a (o.take n)
      rw [hjn, hcn] at hge
      have I := inv θ κ (capRef Δ s1) S M k p hκ hk (o.take n)
      have hsum : (k:ℝ) * J θ (capRef Δ s1) (j - a)
          ≤ ∑ x ∈ range j, ((DWc Δ s1) (o.take n) x : ℝ) * info θ (capRef Δ s1) ((x:ℤ) - a) := by
        have e : j = a + (j - a) := by omega
        conv_rhs => rw [e, sum_range_add]
        unfold J
        rw [mul_sum]
        refine le_trans (sum_le_sum (fun x hx => ?_))
          (le_add_of_nonneg_left (sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hi _))))
        have e2 : (((a + x : ℕ):ℤ) - a) = (x:ℤ) := by push_cast; ring
        rw [e2]
        refine mul_le_mul_of_nonneg_right ?_ (hi _)
        obtain ⟨n', -, -, -, h3⟩ := I.past (a + x) (by rw [hjn]; have := mem_range.1 hx; omega)
        exact_mod_cast le_trans (le_max_left _ _) h3
      have e3 : ((j:ℤ) - a) = ((j - a : ℕ) : ℤ) := by omega
      rw [e3] at hge
      have e4 : J θ (capRef Δ s1) (j - a + 1)
          = J θ (capRef Δ s1) (j - a) + info θ (capRef Δ s1) ((j - a : ℕ) : ℤ) := by
        unfold J; rw [sum_range_succ]
      rw [e4, mul_add]
      linarith
    refine le_trans ?_ (single_le_sum (fun a _ => hE0 a o) haA)
    simp only [hE]
    rw [if_pos ⟨n, hn, hjn.le, hx, hacc⟩]
  have hsq : Real.sqrt (1/p) * Real.exp (-((k:ℝ) * J θ (capRef Δ s1) (s1+1)))
      ≤ Real.exp (-(c * L)) := by
    have hs : Real.sqrt (1/p) = Real.exp (L/2) := by
      rw [Real.exp_half, hL, Real.exp_log (one_div_pos.2 hp)]
    rw [hs, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have h2 : ∀ a ∈ A, Ex (LEVc Δ s1) θ () m N [] (E a)
      ≤ Real.exp (-(c * L)) * q ^ (j - s1 - a) := by
    intro a ha
    have h3 := hmem a ha
    refine (live_prob θ κ (capRef Δ s1) S M k p hθ0 hθ1 hθm hp hp1
      (fun r => by unfold capRef; omega) m a N j
      (fun j' hj' => hθm (by unfold capRef; omega)) _).trans ?_
    have hJt : J θ (capRef Δ s1) (s1+1) + (j - s1 - a : ℕ) * ι
        ≤ J θ (capRef Δ s1) (j - a + 1) := by
      have e : j - a + 1 = (s1+1) + (j - s1 - a) := by omega
      unfold J
      rw [e, sum_range_add _ (s1+1)]
      refine add_le_add le_rfl ?_
      have := card_nsmul_le_sum (range (j - s1 - a))
        (fun x => info θ (capRef Δ s1) ((s1 + 1 + x : ℕ):ℤ)) ι
        (fun x _ => hinfo.trans (info_cap_mono θ Δ s1 hθ0 hθ1 hθm _ (by omega)))
      rwa [card_range, nsmul_eq_mul] at this
    have h4 := mul_le_mul_of_nonneg_left hJt hk0.le
    have h5 : Real.exp (-((k:ℝ) * J θ (capRef Δ s1) (j - a + 1)))
        ≤ Real.exp (-((k:ℝ) * J θ (capRef Δ s1) (s1+1))) * q ^ (j - s1 - a) := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    refine (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hq0 _)
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [← mul_sum, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h6 : ∑ a ∈ A, q ^ (j - s1 - a) = ∑ t ∈ range (j + 1 - s1), q ^ t := by
    rw [hA, ← sum_range_reflect (fun t => q ^ t)]
    refine sum_congr rfl (fun a _ => ?_)
    congr 1; omega
  rw [h6, geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (j + 1 - s1)]) (by linarith)

/-- Probability of not finishing, with the improved count. -/
theorem not_finished_long (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1 : s1 ≤ S) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ k * J θ (capRef Δ s1) (s1+1)) (hN : k * (m+S) < N) :
    Pr (fun _ => 1) (LEVc Δ s1) θ N m (fun ω o => final (LEVc Δ s1) N ω o < m + S)
      ≤ (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) * (((S + Δ - s1 : ℕ) : ℝ)
          + ((m + s1 - Δ : ℕ) : ℝ)
          * (Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))))) := by
  classical
  set ε := Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))) with hε
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    have := mul_pos hk0 hι; linarith
  have hD : (0:ℝ) < (N:ℝ) - k * (m+S) := by
    have : ((k * (m+S) : ℕ) : ℝ) < (N:ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  set C := (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) hD.le
  set nl : List Bool → ℝ := fun o =>
    ∑ j ∈ range (m+S), if k < (DWc Δ s1) o j then (1:ℝ) else 0 with hnl
  have hbound : Ex (LEVc Δ s1) θ () m N [] nl
      ≤ ((S + Δ - s1 : ℕ) : ℝ) + ((m + s1 - Δ : ℕ) : ℝ) * ε := by
    rw [hnl, Ex_sum]
    set j0 := m + s1 - Δ with hj0
    have h1 : ∀ j ∈ range (m+S), Ex (LEVc Δ s1) θ () m N []
          (fun o => if k < (DWc Δ s1) o j then (1:ℝ) else 0) ≤ (if j < j0 then ε else 1) := by
      intro j _
      split_ifs with h
      · exact long_prob θ κ S M k p hθ0 hθ1 hθm hκ hk hp hp1 Δ m j N s1 hm (by omega) hkap
          c ι hι hinfo hJ
      · refine le_trans (Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ (fun _ => 1) N []
          (fun o _ => ?_)) (le_of_eq (Ex_one θ κ (capRef Δ s1) S M k p m N 1 []))
        split_ifs <;> norm_num
    refine (sum_le_sum h1).trans ?_
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, add_comm]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hε0)
    · have : (range (m+S)).filter (fun j => ¬ j < j0) ⊆ Ico j0 (m+S) := fun j hj => by
        rw [mem_filter, mem_range] at hj; rw [mem_Ico]; omega
      have := card_le_card this
      rw [Nat.card_Ico] at this
      exact_mod_cast (show _ ≤ S + Δ - s1 by omega)
    · have : (range (m+S)).filter (fun j => j < j0) ⊆ range j0 := fun j hj => by
        rw [mem_filter] at hj; exact mem_range.2 hj.2
      have := card_le_card this
      rw [card_range] at this
      exact_mod_cast this
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound hC0)
  have hlin : Ex (LEVc Δ s1) θ () m N [] (fun o => C * nl o)
      = C * Ex (LEVc Δ s1) θ () m N [] nl := DiscreteLowerBound.Ex_mul (LEVc Δ s1) θ () m N [] C _
  rw [← hlin, Pr_eq]
  refine Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ _ N [] (fun o ho => ?_)
  have hoN : o.length = N := by simpa using ho
  have hnlc : nl o = (((range (m+S)).filter (fun j => k < (DWc Δ s1) o j)).card : ℝ) := by
    simp only [hnl, sum_boole]
  split_ifs with h
  swap
  · rw [hnlc]; exact mul_nonneg hC0 (Nat.cast_nonneg _)
  rw [final_eq θ κ (capRef Δ s1) S M k p N o hoN] at h
  have h1 : N ≤ k * (m+S) + κ ((S:ℤ) - 1)
      * ((range (m+S)).filter (fun j => k < (DWc Δ s1) o j)).card := by
    by_contra h2
    have := finished_long θ κ (capRef Δ s1) S M k p hκ hk m o (by omega)
    omega
  have h2 : (N:ℝ) ≤ k * (m+S) + κ ((S:ℤ) - 1)
      * (((range (m+S)).filter (fun j => k < (DWc Δ s1) o j)).card : ℝ) := by
    exact_mod_cast h1
  rw [hnlc, hC, div_mul_eq_mul_div, le_div_iff₀ hD, one_mul]
  linarith

end Prob

/-! ## The sharp price -/

/-- Cumulative information `Σ_{0 ≤ r ≤ s} -log(1 - θ r)`. -/
noncomputable def Jc (θ : ℤ → ℝ) (s : ℕ) : ℝ := ∑ r ∈ range (s+1), info1 θ (r:ℤ)

/-- The discrete price: `max_{s<S} min(k s, 1/Jc s)`. -/
noncomputable def kstar (θ : ℤ → ℝ) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S) : ℝ :=
  (range S).sup' (nonempty_range_iff.2 hS.ne')
    (fun s => if Jc θ s = 0 then k s else min (k s) (1 / Jc θ s))

/-- The demand at error level `p = e^{-L}`. -/
noncomputable def demand (k : ℤ → ℝ) (L : ℝ) (r : ℤ) : ℕ := ⌈L * k r⌉₊

lemma demand_mono {k : ℤ → ℝ} (hk : Monotone k) {L : ℝ} (hL : 0 ≤ L) :
    Monotone (demand k L) := fun _ _ h => Nat.ceil_mono (mul_le_mul_of_nonneg_left (hk h) hL)

section Main

variable (θ : ℤ → ℝ) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S)
variable (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
variable (hθz : ∀ r < 0, θ r = 0) (hkm : Monotone k) (hkz : ∀ r < 0, k r = 0)
include hθ0 hθ1 hθm hθz hkm hkz

omit hθm hθz hθ0 hθ1 in
lemma k_nonneg (r : ℤ) : 0 ≤ k r := by
  rcases lt_or_ge r 0 with h | h
  · rw [hkz r h]
  · have h1 := hkm (show (-1:ℤ) ≤ r by omega)
    rwa [hkz (-1) (by norm_num)] at h1

omit hθm hθz hkm hkz in
lemma Jc_nonneg (s : ℕ) : 0 ≤ Jc θ s :=
  sum_nonneg (fun _ _ => DiscreteLowerBound.info1_nonneg θ hθ0 hθ1 _)

omit hθm hθz hθ0 hθ1 in
lemma kstar_nonneg (hJ : ∀ s, 0 ≤ Jc θ s) : 0 ≤ kstar θ k S hS := by
  refine le_trans ?_ (le_sup' _ (mem_range.2 hS))
  split_ifs
  · exact k_nonneg k hkm hkz _
  · exact le_min (k_nonneg k hkm hkz _) (one_div_nonneg.2 (hJ _))

/-- Above the price: either every demand is below the pace, or some exclusion level works. -/
lemma above (a : ℝ) (ha : kstar θ k S hS < a) :
    k ((S:ℤ) - 1) < a ∨ ∃ s1 < S, k ((s1:ℤ) - 1) < a ∧ 1 < a * Jc θ s1 := by
  classical
  by_cases h : k ((S:ℤ) - 1) < a
  · exact Or.inl h
  right
  have ha0 : 0 < a :=
    lt_of_le_of_lt (kstar_nonneg θ k S hS hkm hkz (Jc_nonneg θ hθ0 hθ1)) ha
  have hex : ∃ s : ℕ, a ≤ k s := by
    refine ⟨S - 1, ?_⟩
    have : ((S - 1 : ℕ) : ℤ) = (S:ℤ) - 1 := by omega
    rw [this]; exact not_lt.1 h
  set s1 := Nat.find hex with hs1
  have h1 : a ≤ k s1 := Nat.find_spec hex
  have h2 : s1 < S := by
    have : s1 ≤ S - 1 := by
      refine Nat.find_le ?_
      have : ((S - 1 : ℕ) : ℤ) = (S:ℤ) - 1 := by omega
      rw [this]; exact not_lt.1 h
    omega
  refine ⟨s1, h2, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos s1 with h0 | h0
    · rw [h0, hkz _ (by norm_num)]; exact ha0
    · have := Nat.find_min hex (show s1 - 1 < s1 by omega)
      have e : ((s1 - 1 : ℕ) : ℤ) = (s1:ℤ) - 1 := by omega
      rw [e] at this; exact not_le.1 this
  · have h3 : (if Jc θ s1 = 0 then k s1 else min (k s1) (1 / Jc θ s1)) < a :=
      lt_of_le_of_lt (le_sup' (fun s : ℕ => if Jc θ s = 0 then k s else min (k s) (1 / Jc θ s))
        (mem_range.2 h2)) ha
    split_ifs at h3 with hz
    · exact absurd h3 (not_lt.2 h1)
    have hJ : 0 < Jc θ s1 := lt_of_le_of_ne (Jc_nonneg θ hθ0 hθ1 _) (Ne.symm hz)
    have h4 : 1 / Jc θ s1 < a := by
      rcases min_lt_iff.1 h3 with h | h
      · exact absurd h (not_lt.2 h1)
      · exact h
    rwa [div_lt_iff₀ hJ] at h4

set_option maxHeartbeats 2000000 in
/-- **Attainment.** -/
theorem sharp_upper (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∀ M ≥ M0, ∃ lv : Unit → List Bool → ℕ,
      (∀ ω l t, lv ω l ≤ lv ω (l ++ t)) ∧ ∀ m ≤ M,
        Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * M⌉₊ m
            (Violated lv ⌈(kstar θ k S hS + δ) * L * M⌉₊ (demand k L) S m) ≤ Real.exp (-L)
        ∧ Pr (fun _ => 1) lv θ ⌈(kstar θ k S hS + δ) * L * M⌉₊ m
            (fun ω o => final lv ⌈(kstar θ k S hS + δ) * L * M⌉₊ ω o < m + S) ≤ q := by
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
    fun L hL M hM => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL4 : 4/δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL0 : 0 < L := by linarith
  set kp := ⌈L * a⌉₊ with hkp
  have hkp1 : 1 ≤ kp := Nat.one_le_iff_ne_zero.2 (by
    rw [hkp]; exact (Nat.ceil_pos.2 (mul_pos hL0 ha0)).ne')
  have hkpU : (kp:ℝ) ≤ L * a + 1 := (Nat.ceil_lt_add_one (mul_nonneg hL0.le ha0.le)).le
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
  refine ⟨lev θ (demand k L) (capRef Δ s1) S M kp p, lev_mono _ _ _ _ _ _ _, fun m hm => ?_⟩
  refine ⟨safety θ (demand k L) (capRef Δ s1) S M kp p hθ0 hθ1 hκ hkp1 hp0 hp1 m N hm, ?_⟩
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
    refine le_trans (Ex_le θ (demand k L) (capRef Δ s1) S M kp p m hθ0 hθ1 _ (fun _ => 0) N []
      (fun o ho => ?_)) (le_trans (le_of_eq (Ex_one _ _ _ _ _ _ _ m N 0 [])) hq.le)
    have hoN : o.length = N := by simpa using ho
    rw [if_neg]
    rw [final_eq θ (demand k L) (capRef Δ s1) S M kp p N o hoN, not_lt]
    exact finished_oblivious θ (demand k L) (capRef Δ s1) S M kp p hκ hkp1 hK m o (by omega)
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
    refine (not_finished_long θ (demand k L) S M kp p hθ0 hθ1 hθm hκ hkp1 hp0 hp1 Δ m N s1 hm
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

/-- **Lower bound.**  No controller does better. -/
theorem sharp_lower (δ q : ℝ) (hδ : 0 < δ) (hq : q < 1) :
    ∃ L0 : ℝ, ∀ L ≥ L0, ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (_ : ∀ ω, 0 ≤ μ ω)
      (lv : Ω → List Bool → ℕ) (_ : ∀ ω l t, lv ω l ≤ lv ω (l ++ t)) (M N : ℕ),
      (∀ m ≤ M, Pr μ lv θ N m (Violated lv N (demand k L) S m) ≤ Real.exp (-L)) →
      1 - q ≤ Pr μ lv θ N M (fun ω o => M + S ≤ final lv N ω o) →
      (kstar θ k S hS - δ) * L * M ≤ N := by
  classical
  set ks := kstar θ k S hS with hks
  rcases le_or_gt ks δ with hsmall | hbig
  · refine ⟨0, fun L hL Ω _ μ _ lv _ M N _ _ => ?_⟩
    have h1 : (ks - δ) * L * M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL) (Nat.cast_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  obtain ⟨s, hsS, hmax⟩ := exists_mem_eq_sup' (nonempty_range_iff.2 hS.ne')
    (fun s : ℕ => if Jc θ s = 0 then k s else min (k s) (1 / Jc θ s))
  have hsS' : s < S := mem_range.1 hsS
  change ks = _ at hmax
  set a := ks - δ/2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hJ0 := Jc_nonneg θ hθ0 hθ1 s
  have hak : a ≤ k s ∧ a * Jc θ s < 1 := by
    split_ifs at hmax with hz
    · refine ⟨by rw [ha, hmax]; linarith, by rw [hz, mul_zero]; exact one_pos⟩
    have hJpos : 0 < Jc θ s := lt_of_le_of_ne hJ0 (Ne.symm hz)
    have h1 : ks ≤ k s := hmax ▸ min_le_left _ _
    have h2 : ks ≤ 1 / Jc θ s := hmax ▸ min_le_right _ _
    refine ⟨by rw [ha]; linarith, ?_⟩
    have h3 : ks * Jc θ s ≤ 1 := by rwa [le_div_iff₀ hJpos] at h2
    have h4 := mul_lt_mul_of_pos_right (show a < ks by rw [ha]; linarith) hJpos
    linarith
  obtain ⟨hak1, hak2⟩ := hak
  set β := (1 - a * Jc θ s) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set X := δ * (1-q) / (2 * a) with hX
  have hX0 : 0 < X := by
    have : 0 < 1 - q := by linarith
    positivity
  refine ⟨max (max 0 (Jc θ s / β)) (-Real.log X / β), fun L hL Ω _ μ hμ lv hlv M N hsafe hdone => ?_⟩
  have hL0 : 0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1 : Jc θ s ≤ L * β := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    rwa [div_le_iff₀ hβ0] at this
  have hL2 : -Real.log X ≤ L * β := by
    have := le_trans (le_max_right _ _) hL
    rwa [div_le_iff₀ hβ0] at this
  set κ' : ℤ → ℕ := fun r => ⌈L * min a (k r)⌉₊ with hκ'
  have hκs : κ' s = ⌈L * a⌉₊ := by simp only [hκ', min_eq_left hak1]
  have hle : ∀ r, κ' r ≤ demand k L r := fun r =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (min_le_right _ _) hL0)
  have hsafe' : ∀ m ∈ range (M+1), Pr μ lv θ N m (Violated lv N κ' S m) ≤ Real.exp (-L) := by
    intro m hm
    refine le_trans ?_ (hsafe m (Nat.lt_succ_iff.1 (mem_range.1 hm)))
    unfold DiscreteLowerBound.Pr DiscreteLowerBound.Exp
    refine sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω))
    refine DiscreteLowerBound.Ex_mono lv θ hθ0 hθ1 ω m N [] _ _ (fun o _ => ?_)
    dsimp only
    rw [List.nil_append]
    by_cases h : Violated lv N κ' S m ω o
    · have h' : Violated lv N (demand k L) S m ω o := by
        obtain ⟨j, h1, h2, h3⟩ := h
        exact ⟨j, h1, h2, lt_of_lt_of_le h3 (hle _)⟩
      rw [if_pos h, if_pos h']
    · rw [if_neg h]; split_ifs <;> norm_num
  set c := L * ((1 + a * Jc θ s) / 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg hL0 (by
    have := mul_nonneg ha0.le hJ0; linarith)
  have hsum : ∀ n : ℕ, ∑ v ∈ range n, info1 θ ((s:ℤ) - v) ≤ Jc θ s := by
    intro n
    have hz : ∀ v : ℕ, s < v → info1 θ ((s:ℤ) - v) = 0 := fun v hv => by
      unfold info1; rw [hθz _ (by omega)]; simp
    have h1 : ∑ v ∈ range n, info1 θ ((s:ℤ) - v) ≤ ∑ v ∈ range (s+1), info1 θ ((s:ℤ) - v) := by
      rcases le_total n (s+1) with h | h
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h)
          (fun _ _ _ => DiscreteLowerBound.info1_nonneg θ hθ0 hθ1 _)
      · refine le_of_eq (sum_subset (range_mono h) (fun v _ hv => ?_)).symm
        exact hz v (by rw [mem_range] at hv; omega)
    refine h1.trans (le_of_eq ?_)
    unfold Jc
    rw [← sum_range_reflect (fun r => info1 θ (r:ℤ)) (s+1)]
    refine sum_congr rfl (fun v hv => ?_)
    have := mem_range.1 hv
    congr 1; omega
  have hkJ : (κ' s : ℝ) * Jc θ s ≤ c := by
    rw [hκs, hc]
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hL0 ha0.le)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hJ0
    rw [hβ] at hL1
    nlinarith
  have main := DiscreteLowerBound.lower_bound μ lv θ N hθ0 hθ1 hθm hlv hμ κ' S M s hsS' (Jc θ s) c
    (Real.exp (-L)) q hc0 hq hsum hkJ (range (M+1))
    (fun m hm => Nat.lt_succ_iff.1 (mem_range.1 hm)) hsafe' hdone
  rw [card_range] at main
  have hpe : Real.exp (-L) * Real.exp c ≤ X := by
    rw [← Real.exp_add]
    have : -L + c = -(L * β) := by rw [hc, hβ]; ring
    rw [this]
    calc Real.exp (-(L * β)) ≤ Real.exp (Real.log X) := Real.exp_le_exp.2 (by linarith)
      _ = X := Real.exp_log hX0
  have hq1 : 0 < 1 - q := by linarith
  have h1 : 1 - δ / (2 * a) ≤ 1 - Real.exp (-L) * Real.exp c / (1-q) := by
    have : Real.exp (-L) * Real.exp c / (1-q) ≤ δ / (2 * a) := by
      rw [div_le_iff₀ hq1]
      refine hpe.trans (le_of_eq ?_)
      rw [hX]; ring
    linarith
  have hks' : (ks - δ) = a * (1 - δ / (2 * a)) := by
    have e : a * (δ / (2 * a)) = δ / 2 := by
      have := ha0.ne'
      field_simp
    rw [mul_sub, mul_one, e, ha]; ring
  rcases le_or_gt (1 - δ / (2 * a)) 0 with h2 | h2
  · have : (ks - δ) * L * M ≤ 0 := by
      rw [hks']
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha0.le h2) hL0) (Nat.cast_nonneg _)
    exact this.trans (Nat.cast_nonneg _)
  refine le_trans ?_ main
  have h3 : L * a ≤ κ' s := by rw [hκs]; exact Nat.le_ceil _
  have h4 : L * a * M ≤ (κ' s : ℝ) * ((M+1 : ℕ) : ℝ) :=
    mul_le_mul h3 (by push_cast; linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h5 := mul_le_mul h4 h1 h2.le (by positivity)
  refine le_trans (le_of_eq ?_) h5
  rw [hks']; ring

end Main

end CountingSharpPrice
