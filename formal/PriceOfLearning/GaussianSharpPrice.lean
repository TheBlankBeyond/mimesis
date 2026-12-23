import PriceOfLearning.GaussianController
import PriceOfLearning.CountingSharpPrice

/-!
# Sharp price on a fixed grid, Gaussian sensor

`H` and `k` are nondecreasing and vanish below relative level `0`; `S ≥ 1` is fixed; `p = exp (-L)`. The price is
`kstarG = max_{s<S} min (k s) (1 / Jg s)` with `Jg s = Σ_{r ≤ s} H r ^ 2 / (2 v)`.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DiscreteLowerBound (GEx GPr GViolated ind cdwell ginfo)
open GaussianController
open CountingSharpPrice (demand demand_mono)

namespace GaussianSharpPrice

section Controller

variable (H : ℤ → ℝ) (v : ℝ≥0) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S M k : ℕ) (p : ℝ)

local notation "ST" => st H v κ ρ S M k p
local notation "T" => tau κ S M k
local notation "LEV" => glev H v κ ρ S M k p
local notation "DW" => dw H v κ ρ S M k p

/-- A level held longer than the pace was held at exactly `k` steps at some earlier time. -/
lemma long_visit (hκ : Monotone κ) (hk : 1 ≤ k) (j : ℕ) (l : List ℝ) (h : k < DW l j) :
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
      · have I := inv H v κ ρ S M k p hκ hk l
        have e : DW l j = k := by omega
        refine ⟨l.length, by simp, ?_⟩
        rw [List.take_left]
        exact ⟨hj, by rw [I.cur, hj, e]⟩
      · omega

/-- While held after `k` steps, an unexcluded type has relative position at least `s1`. -/
lemma long_visit_type (hκ : Monotone κ) (hk : 1 ≤ k) (s1 : ℕ) (hkap : κ ((s1:ℤ) - 1) ≤ k)
    (l : List ℝ) (hc : (ST l).c = k) : mhat M (ST l).x + s1 ≤ (ST l).j := by
  by_contra h
  have I := inv H v κ ρ S M k p hκ hk l
  have h1 := I.lt
  have h2 : T (ST l).x (ST l).j ≤ k := by
    refine max_le le_rfl (le_trans (hκ ?_) hkap)
    refine le_trans (min_le_left _ _) ?_
    omega
  omega

/-- **Completion, pathwise, with the improved count**: only levels held longer than `k` cost. -/
theorem finished_long (hκ : Monotone κ) (hk : 1 ≤ k) (m : ℕ) (o : List ℝ)
    (h : k * (m+S) + κ ((S:ℤ) - 1) * ((range (m+S)).filter (fun j => k < DW o j)).card
      < o.length) : m + S ≤ (ST o).j := by
  by_contra hlt
  rw [not_le] at hlt
  have I := inv H v κ ρ S M k p hκ hk o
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
    (o : List ℝ) (h : k * (m+S) < o.length) : m + S ≤ (ST o).j := by
  refine finished_long H v κ ρ S M k p hκ hk m o ?_
  have : (range (m+S)).filter (fun j => k < DW o j) = ∅ := by
    refine filter_eq_empty_iff.2 (fun j _ hj => ?_)
    obtain ⟨n, -, h1, h2⟩ := long_visit H v κ ρ S M k p hκ hk j o hj
    have I := inv H v κ ρ S M k p hκ hk (o.take n)
    have h3 := I.lt
    have h4 : T (ST (o.take n)).x (ST (o.take n)).j ≤ k :=
      max_le le_rfl (le_trans (hκ (min_le_right _ _)) hK)
    omega
  rw [this, card_empty, mul_zero, add_zero]; exact h
end Controller

lemma GEx_sum {Ω : Type*} [Fintype Ω] (lv : Ω → ℕ → (ℕ → ℝ) → ℕ) (H : ℤ → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hlm : ∀ ω i, Measurable (lv ω i)) (ω : Ω) (m N : ℕ) (f : ℕ → (ℕ → ℝ) → ℝ≥0∞)
    (hf : ∀ a, Measurable (f a)) (F : Finset ℕ) :
    GEx lv H v ω m N 0 0 (fun z => ∑ a ∈ F, f a z) = ∑ a ∈ F, GEx lv H v ω m N 0 0 (f a) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 0 (fun _ _ => rfl)
  | insert a F ha ih =>
    simp only [sum_insert ha]
    rw [← ih]
    exact DiscreteLowerBound.GEx_add _ H v hv hlm _ _ _ _ _ _ _ (hf a)

section Prob

variable (H : ℤ → ℝ) (v : ℝ≥0) (κ : ℤ → ℕ) (S M k : ℕ) (p : ℝ)

local notation "STc" Δ:max s1:max => st H v κ (capRef Δ s1) S M k p
local notation "LEVc" Δ:max s1:max => glev H v κ (capRef Δ s1) S M k p
local notation "DWc" Δ:max s1:max => dw H v κ (capRef Δ s1) S M k p

lemma meas_long (ρ : ℤ → ℤ) (N j : ℕ) :
    MeasurableSet {z : ℕ → ℝ | k < dw H v κ ρ S M k p (hist z N) j} := by
  have h : Measurable (fun z : ℕ → ℝ => cdwell (fun i => glev H v κ ρ S M k p () i z) N j) := by
    simp only [cdwell, card_filter]
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact (Measurable.of_discrete (f := fun l : ℕ => if l = j then 1 else 0)).comp
      (measurable_glev H v κ ρ S M k p () i)
  simp only [dwell_hist] at h
  exact h (MeasurableSet.of_discrete (s := {d : ℕ | k < d}))

/-- Probability that a level well below the truth is held longer than the pace. -/
theorem long_prob (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (t : ℝ)
    (ht : 0 < t) (ht1 : t < 1) (hp : 0 < p) (hp1 : p < 1) (Δ m j N s1 : ℕ) (hm : m ≤ M)
    (hj : j + Δ < m + s1) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info H v (capRef Δ s1) s1)
    (hJ : (1 + c) * Real.log (1/p) ≤ (1 - t) * ((k:ℝ) * J H v (capRef Δ s1) (s1+1))) :
    GEx (LEVc Δ s1) H v () m N 0 0 (fun z => ind (k < (DWc Δ s1) (hist z N) j))
      ≤ ENNReal.ofReal (exp (-(t * c * Real.log (1/p))) / (1 - exp (-(t * (1-t) * (k * ι))))) := by
  classical
  set L := Real.log (1/p) with hL
  set q := exp (-(t * (1-t) * (k * ι))) with hq
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 0 < t * (1-t) := mul_pos ht (by linarith)
  have hq1 : q < 1 := exp_lt_one_iff.2 (by have := mul_pos ht' (mul_pos hk0 hι); linarith)
  have hq0 : 0 ≤ q := (exp_pos _).le
  set A := range (j + 1 - s1) with hA
  have hmem : ∀ a ∈ A, a + s1 ≤ j := fun a ha => by rw [hA, mem_range] at ha; omega
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun a z =>
    ind (∃ n ≤ N, ((STc Δ s1) (hist z n)).j = j ∧ ((STc Δ s1) (hist z n)).c = k
      ∧ ¬ ((STc Δ s1) (hist z n)).x a) with hf
  have hfm : ∀ a, Measurable (f a) := by
    intro a
    refine DiscreteLowerBound.measurable_ind {z | ∃ n ≤ N, ((STc Δ s1) (hist z n)).j = j
      ∧ ((STc Δ s1) (hist z n)).c = k ∧ ¬ ((STc Δ s1) (hist z n)).x a} ?_
    have e : {z : ℕ → ℝ | ∃ n ≤ N, ((STc Δ s1) (hist z n)).j = j ∧ ((STc Δ s1) (hist z n)).c = k
          ∧ ¬ ((STc Δ s1) (hist z n)).x a}
        = ⋃ n ∈ range (N+1), ({z | ((STc Δ s1) (hist z n)).j = j}
            ∩ ({z | ((STc Δ s1) (hist z n)).c = k} ∩ {z | ((STc Δ s1) (hist z n)).x a}ᶜ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop, Set.mem_inter_iff,
        Set.mem_compl_iff, Nat.lt_succ_iff]
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable _) (fun n _ => ?_)
    obtain ⟨hj', hc', -, hx⟩ := meas_st H v κ (capRef Δ s1) S M k p n
    exact (hj' (MeasurableSet.singleton j)).inter
      ((hc' (MeasurableSet.singleton k)).inter (hx a).compl)
  have h1 : GEx (LEVc Δ s1) H v () m N 0 0 (fun z => ind (k < (DWc Δ s1) (hist z N) j))
      ≤ ∑ a ∈ A, GEx (LEVc Δ s1) H v () m N 0 0 (f a) := by
    rw [← GEx_sum _ H v hv (measurable_glev H v κ (capRef Δ s1) S M k p) _ _ _ f hfm]
    refine DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ _ (fun z => ?_)
    unfold ind
    split_ifs with h
    swap
    · exact zero_le
    obtain ⟨n, hn, hjn, hcn⟩ := long_visit H v κ (capRef Δ s1) S M k p hκ hk j _ h
    rw [hist_length] at hn
    rw [hist_take z hn] at hjn hcn
    have hty := long_visit_type H v κ (capRef Δ s1) S M k p hκ hk s1 hkap _ hcn
    rw [hjn] at hty
    set a := mhat M ((STc Δ s1) (hist z n)).x with ha
    have haA : a ∈ A := by rw [hA, mem_range]; omega
    have ham : a < M := by omega
    have hx : ¬ ((STc Δ s1) (hist z n)).x a := by
      have hspec : ¬ ((STc Δ s1) (hist z n)).x a ∨ a = M := by
        rw [ha]
        exact Nat.find_spec (p := fun b => ¬ ((STc Δ s1) (hist z n)).x b ∨ b = M) ⟨M, Or.inr rfl⟩
      exact hspec.resolve_right (ne_of_lt ham)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun a => f a z) (fun _ _ => zero_le) haA)
    show (1:ℝ≥0∞) = f a z
    exact (ite_eq_left (show ∃ n ≤ N, ((STc Δ s1) (hist z n)).j = j ∧ ((STc Δ s1) (hist z n)).c = k
      ∧ ¬ ((STc Δ s1) (hist z n)).x a from ⟨n, hn, hjn, hcn, hx⟩)).symm
  have h2 : ∀ a ∈ A, GEx (LEVc Δ s1) H v () m N 0 0 (f a)
      ≤ ENNReal.ofReal (exp (-(t * c * L)) * q ^ (j - s1 - a)) := by
    intro a ha
    have h3 := hmem a ha
    have h4 := live_prob H v κ (capRef Δ s1) S M k p hv hHm (fun r => by unfold capRef; omega)
      t ht ht1.le hp hp1 m a N j (fun j' hj' => by unfold capRef; omega)
      ((k:ℝ) * J H v (capRef Δ s1) (j - a + 1))
    refine le_trans (DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ _ (fun z => ?_))
      (h4.trans (ENNReal.ofReal_le_ofReal ?_))
    · simp only [hf]
      unfold ind
      split_ifs with hE hL'
      · exact le_rfl
      · obtain ⟨n, hn, hjn, hcn, hx⟩ := hE
        refine (hL' ⟨n, by rw [hist_length]; exact hn, ?_⟩).elim
        rw [hist_take z hn]
        refine ⟨le_of_eq hjn, hx, ?_⟩
        have hi : ∀ r, 0 ≤ info H v (capRef Δ s1) r := fun r => div_nonneg (sq_nonneg _) (by positivity)
        have hge := acc_ge H v κ (capRef Δ s1) S M k p hκ hk a (hist z n)
        rw [hjn, hcn] at hge
        have I := inv H v κ (capRef Δ s1) S M k p hκ hk (hist z n)
        have hsum : (k:ℝ) * J H v (capRef Δ s1) (j - a)
            ≤ ∑ x ∈ range j, ((DWc Δ s1) (hist z n) x : ℝ) * info H v (capRef Δ s1) ((x:ℤ) - a) := by
          have e : j = a + (j - a) := by omega
          conv_rhs => rw [e, sum_range_add]
          unfold J
          rw [mul_sum]
          refine le_trans (sum_le_sum (fun x hx' => ?_))
            (le_add_of_nonneg_left (sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hi _))))
          have e2 : (((a + x : ℕ):ℤ) - a) = (x:ℤ) := by push_cast; ring
          rw [e2]
          refine mul_le_mul_of_nonneg_right ?_ (hi _)
          obtain ⟨n', -, -, -, h3'⟩ := I.past (a + x) (by rw [hjn]; have := mem_range.1 hx'; omega)
          exact_mod_cast le_trans (le_max_left _ _) h3'
        have e3 : ((j:ℤ) - a) = ((j - a : ℕ) : ℤ) := by omega
        rw [e3] at hge
        have e4 : J H v (capRef Δ s1) (j - a + 1)
            = J H v (capRef Δ s1) (j - a) + info H v (capRef Δ s1) ((j - a : ℕ) : ℤ) := by
          unfold J; rw [sum_range_succ]
        rw [e4, mul_add]
        linarith
      · exact zero_le
      · exact le_rfl
    have hJt : J H v (capRef Δ s1) (s1+1) + (j - s1 - a : ℕ) * ι
        ≤ J H v (capRef Δ s1) (j - a + 1) := by
      have e : j - a + 1 = (s1+1) + (j - s1 - a) := by omega
      unfold J
      rw [e, sum_range_add _ (s1+1)]
      refine add_le_add le_rfl ?_
      have hmono : ∀ u : ℕ, s1 ≤ u →
          info H v (capRef Δ s1) s1 ≤ info H v (capRef Δ s1) u := by
        intro u hu
        have e1 : capRef Δ s1 (u:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
        have e2 : capRef Δ s1 (s1:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
        unfold info; rw [e1, e2]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
        · exact sub_nonneg.2 (hHm (by omega))
        · exact sub_le_sub_right (hHm (by exact_mod_cast hu)) _
      have := card_nsmul_le_sum (range (j - s1 - a))
        (fun x => info H v (capRef Δ s1) ((s1 + 1 + x : ℕ):ℤ)) ι
        (fun x _ => hinfo.trans (hmono _ (by omega)))
      rwa [card_range, nsmul_eq_mul] at this
    rw [hq, ← exp_nat_mul, ← exp_add, exp_le_exp, ← hL]
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJt hk0.le) ht'.le
    have h6 := mul_le_mul_of_nonneg_left hJ ht.le
    nlinarith
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (exp_pos _).le (pow_nonneg hq0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sum, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h6 : ∑ a ∈ A, q ^ (j - s1 - a) = ∑ u ∈ range (j + 1 - s1), q ^ u := by
    rw [hA, ← sum_range_reflect (fun u => q ^ u)]
    refine sum_congr rfl (fun a _ => ?_)
    congr 1; omega
  rw [h6, geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (j + 1 - s1)]) (by linarith)

open Classical in
/-- Probability of not finishing, with the improved count. -/
theorem not_finished_long (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (t : ℝ)
    (ht : 0 < t) (ht1 : t < 1) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1 : s1 ≤ S) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info H v (capRef Δ s1) s1)
    (hJ : (1 + c) * Real.log (1/p) ≤ (1 - t) * ((k:ℝ) * J H v (capRef Δ s1) (s1+1)))
    (hN : k * (m+S) < N) :
    GPr (LEVc Δ s1) H v N (fun _ => 1) m (fun ω z => ind ((LEVc Δ s1) ω N z < m + S))
      ≤ ENNReal.ofReal ((κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) * (((S + Δ - s1 : ℕ) : ℝ)
          + ((m + s1 - Δ : ℕ) : ℝ) * (exp (-(t * c * Real.log (1/p)))
              / (1 - exp (-(t * (1-t) * (k * ι))))))) := by
  set ε := exp (-(t * c * Real.log (1/p))) / (1 - exp (-(t * (1-t) * (k * ι)))) with hε
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 0 < t * (1-t) := mul_pos ht (by linarith)
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (exp_pos _).le (sub_nonneg.2 (exp_le_one_iff.2 ?_))
    have := mul_pos ht' (mul_pos hk0 hι); linarith
  have hD : (0:ℝ) < (N:ℝ) - k * (m+S) := by
    have : ((k * (m+S) : ℕ) : ℝ) < (N:ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  set C := (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) hD.le
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun j z => ind (k < (DWc Δ s1) (hist z N) j) with hf
  have hfm : ∀ j, Measurable (f j) := fun j =>
    DiscreteLowerBound.measurable_ind _ (meas_long H v κ S M k p (capRef Δ s1) N j)
  have hbound : ∑ j ∈ range (m+S), GEx (LEVc Δ s1) H v () m N 0 0 (f j)
      ≤ ENNReal.ofReal (((S + Δ - s1 : ℕ) : ℝ) + ((m + s1 - Δ : ℕ) : ℝ) * ε) := by
    set j0 := m + s1 - Δ with hj0
    have h1 : ∀ j ∈ range (m+S), GEx (LEVc Δ s1) H v () m N 0 0 (f j)
        ≤ (if j < j0 then ENNReal.ofReal ε else 1) := by
      intro j _
      split_ifs with h
      · exact long_prob H v κ S M k p hv hHm hκ hk t ht ht1 hp hp1 Δ m j N s1 hm (by omega) hkap
          c ι hι hinfo hJ
      · refine le_trans (DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ (fun _ => 1) (fun z => ?_))
          (le_of_eq (DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 1 (fun _ _ => rfl)))
        simp only [hf]; unfold ind; split_ifs <;> simp
    refine (sum_le_sum h1).trans ?_
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, add_comm,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hε0),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine add_le_add ?_ (mul_le_mul_left ?_ _)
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
  rw [ENNReal.ofReal_mul hC0]
  refine le_trans ?_ (mul_le_mul_right hbound (ENNReal.ofReal C))
  rw [← GEx_sum _ H v hv (measurable_glev H v κ (capRef Δ s1) S M k p) _ _ _ f hfm,
    ← DiscreteLowerBound.GEx_mul _ H v _ _ _ _ _ _ ENNReal.ofReal_ne_top]
  unfold GPr
  rw [Fintype.sum_unique, one_mul]
  refine DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ _ (fun z => ?_)
  beta_reduce
  by_cases h : (LEVc Δ s1) default N z < m + S
  swap
  · unfold ind; rw [ite_eq_right h]; exact zero_le
  set nb := ((range (m+S)).filter (fun j => k < (DWc Δ s1) (hist z N) j)).card with hnb
  have hcount : ∑ j ∈ range (m+S), f j z = (nb : ℝ≥0∞) := by
    rw [hnb, card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [hf, ind]
    split_ifs <;> simp
  have h1 : N ≤ k * (m+S) + κ ((S:ℤ) - 1) * nb := by
    by_contra h2
    have := finished_long H v κ (capRef Δ s1) S M k p hκ hk m (hist z N)
      (by rw [hist_length, ← hnb]; exact Nat.lt_of_not_le h2)
    change (st H v κ (capRef Δ s1) S M k p (hist z N)).j < m + S at h
    omega
  have h2 : (N:ℝ) ≤ k * (m+S) + κ ((S:ℤ) - 1) * nb := by exact_mod_cast h1
  have h3 : (1:ℝ) ≤ C * nb := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hD, one_mul]; linarith
  unfold ind
  rw [ite_eq_left h, hcount, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC0,
    ENNReal.one_le_ofReal]
  exact h3

end Prob

/-! ## The sharp price -/

noncomputable def Jg (H : ℤ → ℝ) (v : ℝ≥0) (s : ℕ) : ℝ := ∑ r ∈ range (s+1), ginfo H v (r:ℤ)

noncomputable def kstarG (H : ℤ → ℝ) (v : ℝ≥0) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S) : ℝ :=
  (range S).sup' (nonempty_range_iff.2 hS.ne')
    (fun s => if Jg H v s = 0 then k s else min (k s) (1 / Jg H v s))

/-- A counting sensor with the same information per level, used to reuse the price lemmas. -/
noncomputable def th (H : ℤ → ℝ) (v : ℝ≥0) (r : ℤ) : ℝ := 1 - exp (-(ginfo H v r))

section Main

variable (H : ℤ → ℝ) (v : ℝ≥0) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S)
variable (hv : v ≠ 0) (hHm : Monotone H) (hHz : ∀ r < 0, H r = 0)
variable (hkm : Monotone k) (hkz : ∀ r < 0, k r = 0)

include hHm hHz in
lemma H_nonneg (r : ℤ) : 0 ≤ H r := by
  rcases lt_or_ge r 0 with h | h
  · rw [hHz r h]
  · have h1 := hHm (show (-1:ℤ) ≤ r by omega)
    rwa [hHz (-1) (by norm_num)] at h1

lemma ginfo_nonneg (r : ℤ) : 0 ≤ ginfo H v r := by unfold ginfo; positivity

lemma th_props : (∀ r, 0 ≤ th H v r) ∧ (∀ r, th H v r < 1) := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have : exp (-(ginfo H v r)) ≤ 1 := exp_le_one_iff.2 (by linarith [ginfo_nonneg H v r])
    unfold th; linarith
  · unfold th; linarith [exp_pos (-(ginfo H v r))]

include hHm hHz in
lemma ginfo_mono : Monotone (ginfo H v) := fun a b hab => by
  unfold ginfo
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (H_nonneg H hHm hHz a) (hHm hab) 2) (by positivity)

include hHm hHz in
lemma th_mono : Monotone (th H v) := fun a b hab => by
  have := exp_le_exp.2 (neg_le_neg (ginfo_mono H v hHm hHz hab))
  unfold th; linarith

include hHz in
lemma th_zero (r : ℤ) (hr : r < 0) : th H v r = 0 := by
  simp [th, ginfo, hHz r hr]

lemma Jc_th (s : ℕ) : CountingSharpPrice.Jc (th H v) s = Jg H v s := by
  unfold CountingSharpPrice.Jc Jg
  refine sum_congr rfl (fun r _ => ?_)
  unfold DiscreteLowerBound.info1 th
  rw [sub_sub_cancel, log_exp, neg_neg]

lemma kstar_th : CountingSharpPrice.kstar (th H v) k S hS = kstarG H v k S hS := by
  unfold CountingSharpPrice.kstar kstarG
  simp only [Jc_th]

lemma Jg_nonneg (s : ℕ) : 0 ≤ Jg H v s := sum_nonneg (fun _ _ => ginfo_nonneg H v _)

include hHm hHz hkm hkz in
lemma above (a : ℝ) (ha : kstarG H v k S hS < a) :
    k ((S:ℤ) - 1) < a ∨ ∃ s1 < S, k ((s1:ℤ) - 1) < a ∧ 1 < a * Jg H v s1 := by
  have h := CountingSharpPrice.above (th H v) k S hS (th_props H v).1 (th_props H v).2
    (th_mono H v hHm hHz) (th_zero H v hHz) hkm hkz a (by rwa [kstar_th])
  simpa only [Jc_th] using h

include hkm hkz in
lemma kstarG_nonneg : 0 ≤ kstarG H v k S hS := by
  rw [← kstar_th]
  exact CountingSharpPrice.kstar_nonneg _ k S hS hkm hkz
    (fun s => by rw [Jc_th]; exact Jg_nonneg H v s)

include hv hHm hHz hkm hkz in
set_option maxHeartbeats 2000000 in
/-- **Attainment.** -/
theorem sharp_upper (δ q : ℝ) (hδ : 0 < δ) (hq : 0 < q) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∀ M ≥ M0, ∃ lv : Unit → ℕ → (ℕ → ℝ) → ℕ,
      (∀ ω i, Measurable (lv ω i))
      ∧ (∀ ω n (x x' : ℕ → ℝ), (∀ i < n, x' i = x i) → lv ω n x' = lv ω n x)
      ∧ (∀ ω i x, lv ω i x ≤ lv ω (i+1) x) ∧ ∀ m ≤ M,
        GPr lv H v ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (fun _ => 1) m
            (fun ω x => ind (GViolated lv ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (demand k L) S m ω x))
          ≤ ENNReal.ofReal (exp (-L))
        ∧ GPr lv H v ⌈(kstarG H v k S hS + δ) * L * M⌉₊ (fun _ => 1) m
            (fun ω x => ind (lv ω ⌈(kstarG H v k S hS + δ) * L * M⌉₊ x < m + S))
          ≤ ENNReal.ofReal q := by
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
  set p := exp (-L) with hp
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := exp_lt_one_iff.2 (by linarith)
  have hLp : Real.log (1/p) = L := by
    rw [hp, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hκ := demand_mono hkm hL0.le
  refine ⟨glev H v (demand k L) (capRef Δ s1) S M kp p, measurable_glev _ _ _ _ _ _ _ _,
    glev_causal _ _ _ _ _ _ _ _, glev_mono _ _ _ _ _ _ _ _, fun m hm => ?_⟩
  refine ⟨safety H v (demand k L) (capRef Δ s1) S M kp p hv hHm (fun r => by unfold capRef; omega)
    hκ hkp1 hp0 m N hm, ?_⟩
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
    exact finished_oblivious H v (demand k L) (capRef Δ s1) S M kp p hκ hkp1 hK m (hist z N)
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
    refine (not_finished_long H v (demand k L) S M kp p hv hHm hκ hkp1 t ht0 ht1 hp0 hp1 Δ m N s1
      hm hs1S.le hkap c ι hι0 le_rfl hJc hNk).trans (ENNReal.ofReal_le_ofReal ?_)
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

include hv hHm hHz hkm hkz in
/-- **Lower bound.**  No controller does better. -/
theorem sharp_lower (δ q : ℝ) (hδ : 0 < δ) (hq : q < 1) :
    ∃ L0 : ℝ, ∀ L ≥ L0, ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ≥0∞) (_ : ∑ ω, μ ω = 1)
      (lv : Ω → ℕ → (ℕ → ℝ) → ℕ) (_ : ∀ ω i, Measurable (lv ω i))
      (_ : ∀ ω n (x x' : ℕ → ℝ), (∀ i < n, x' i = x i) → lv ω n x' = lv ω n x)
      (_ : ∀ ω i x, lv ω i x ≤ lv ω (i+1) x) (M N : ℕ),
      (∀ m ≤ M, GPr lv H v N μ m (fun ω x => ind (GViolated lv N (demand k L) S m ω x))
        ≤ ENNReal.ofReal (exp (-L))) →
      ENNReal.ofReal (1 - q) ≤ GPr lv H v N μ M (fun ω x => ind (M + S ≤ lv ω N x)) →
      (kstarG H v k S hS - δ) * L * M ≤ N := by
  classical
  set ks := kstarG H v k S hS with hks
  rcases le_or_gt ks δ with hsmall | hbig
  · refine ⟨0, fun L hL Ω _ μ _ lv _ _ _ M N _ _ => ?_⟩
    have h1 : (ks - δ) * L * M ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL) (Nat.cast_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  obtain ⟨s, hsS, hmax⟩ := exists_mem_eq_sup' (nonempty_range_iff.2 hS.ne')
    (fun s : ℕ => if Jg H v s = 0 then k s else min (k s) (1 / Jg H v s))
  have hsS' : s < S := mem_range.1 hsS
  change ks = _ at hmax
  set a := ks - δ/2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hJ0 := Jg_nonneg H v s
  have hak : a ≤ k s ∧ a * Jg H v s < 1 := by
    split_ifs at hmax with hz
    · refine ⟨by rw [ha, hmax]; linarith, by rw [hz, mul_zero]; exact one_pos⟩
    have hJpos : 0 < Jg H v s := lt_of_le_of_ne hJ0 (Ne.symm hz)
    have h1 : ks ≤ k s := hmax ▸ min_le_left _ _
    have h2 : ks ≤ 1 / Jg H v s := hmax ▸ min_le_right _ _
    refine ⟨by rw [ha]; linarith, ?_⟩
    have h3 : ks * Jg H v s ≤ 1 := by rwa [le_div_iff₀ hJpos] at h2
    have h4 := mul_lt_mul_of_pos_right (show a < ks by rw [ha]; linarith) hJpos
    linarith
  obtain ⟨hak1, hak2⟩ := hak
  set β := (1 - a * Jg H v s) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set th0 := (1 + a * Jg H v s) / 2 with hth
  have hth0 : 0 < th0 := by
    have := mul_nonneg ha0.le hJ0
    rw [hth]; linarith
  have hth1 : th0 < 1 := by rw [hth]; linarith
  set γ := (1 - √th0)^2 with hγ
  have hγ0 : 0 < γ := by
    have h1 : √th0 < 1 := by
      have := sqrt_lt_sqrt hth0.le hth1
      rwa [sqrt_one] at this
    have : 0 < 1 - √th0 := by linarith
    rw [hγ]; positivity
  set X := δ * (1-q) / (2 * a) with hX
  have hX0 : 0 < X := by
    have : 0 < 1 - q := by linarith
    positivity
  refine ⟨max (max 1 (Jg H v s / β)) (-Real.log X / γ),
    fun L hL Ω _ μ hμ lv hlm hcausal hmono M N hsafe hdone => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL)
  have hL1 : Jg H v s ≤ L * β := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    rwa [div_le_iff₀ hβ0] at this
  have hL2 : -Real.log X ≤ L * γ := by
    have := le_trans (le_max_right _ _) hL
    rwa [div_le_iff₀ hγ0] at this
  set κ' : ℤ → ℕ := fun r => ⌈L * min a (k r)⌉₊ with hκ'
  have hκs : κ' s = ⌈L * a⌉₊ := by simp only [hκ', min_eq_left hak1]
  have hle : ∀ r, κ' r ≤ demand k L r := fun r =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (min_le_right _ _) hL0.le)
  have hsafe' : ∀ m ∈ range (M+1), GPr lv H v N μ m (fun ω x => ind (GViolated lv N κ' S m ω x))
      ≤ ENNReal.ofReal (exp (-L)) := by
    intro m hm
    refine le_trans ?_ (hsafe m (Nat.lt_succ_iff.1 (mem_range.1 hm)))
    unfold GPr
    refine sum_le_sum (fun ω _ => mul_le_mul_right ?_ (μ ω))
    refine DiscreteLowerBound.GEx_mono lv H v ω m N 0 0 _ _ (fun x => ?_)
    beta_reduce
    unfold ind
    by_cases h : GViolated lv N κ' S m ω x
    · have h' : GViolated lv N (demand k L) S m ω x := by
        obtain ⟨j, h1, h2, h3⟩ := h
        exact ⟨j, h1, h2, lt_of_lt_of_le h3 (hle _)⟩
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]; exact zero_le
  set c := L * th0 with hc
  have hc0 : 0 < c := mul_pos hL0 hth0
  have hcL : c < L := by
    have := mul_lt_mul_of_pos_left hth1 hL0
    rwa [mul_one] at this
  have hsum : ∀ n : ℕ, ∑ u ∈ range n, ginfo H v ((s:ℤ) - u) ≤ Jg H v s := by
    intro n
    have hz : ∀ u : ℕ, s < u → ginfo H v ((s:ℤ) - u) = 0 := fun u hu => by
      unfold ginfo; rw [hHz _ (by omega)]; simp
    have h1 : ∑ u ∈ range n, ginfo H v ((s:ℤ) - u) ≤ ∑ u ∈ range (s+1), ginfo H v ((s:ℤ) - u) := by
      rcases le_total n (s+1) with h | h
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => ginfo_nonneg H v _)
      · refine le_of_eq (sum_subset (range_mono h) (fun u _ hu => ?_)).symm
        exact hz u (by rw [mem_range] at hu; omega)
    refine h1.trans (le_of_eq ?_)
    unfold Jg
    rw [← sum_range_reflect (fun r => ginfo H v (r:ℤ)) (s+1)]
    refine sum_congr rfl (fun u hu => ?_)
    have := mem_range.1 hu
    congr 1; omega
  have hkJ : (κ' s : ℝ) * Jg H v s ≤ c := by
    rw [hκs, hc, hth]
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg hL0.le ha0.le)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hJ0
    rw [hβ] at hL1
    nlinarith
  obtain ⟨hα, hB⟩ := DiscreteLowerBound.gauss_B L c hc0 hcL
  have main := DiscreteLowerBound.gauss_lower_bound lv H v N hv hlm (H_nonneg H hHm hHz) hHm hcausal
    hmono μ hμ κ' S M s hsS' (Jg H v s) c (exp (-L)) q (√L / √c) hc0.le hα (exp_pos _).le hq
    hsum hkJ (range (M+1)) (fun m hm => Nat.lt_succ_iff.1 (mem_range.1 hm)) hsafe' hdone
  rw [card_range, hB] at main
  have hrt : (√L - √c)^2 = L * γ := by
    have e : √c = √L * √th0 := by rw [hc, sqrt_mul hL0.le]
    rw [e, hγ]
    have : √L - √L * √th0 = √L * (1 - √th0) := by ring
    rw [this, mul_pow, sq_sqrt hL0.le]
  have hpe : exp (-(√L - √c)^2) ≤ X := by
    rw [hrt]
    calc exp (-(L * γ)) ≤ exp (Real.log X) := exp_le_exp.2 (by linarith)
      _ = X := exp_log hX0
  have hq1 : 0 < 1 - q := by linarith
  have h1 : 1 - δ / (2 * a) ≤ 1 - exp (-(√L - √c)^2) / (1-q) := by
    have : exp (-(√L - √c)^2) / (1-q) ≤ δ / (2 * a) := by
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
        (mul_nonpos_of_nonneg_of_nonpos ha0.le h2) hL0.le) (Nat.cast_nonneg _)
    exact this.trans (Nat.cast_nonneg _)
  refine le_trans ?_ main
  have h3 : L * a ≤ κ' s := by rw [hκs]; exact Nat.le_ceil _
  have h4 : L * a * M ≤ (κ' s : ℝ) * ((M+1 : ℕ) : ℝ) :=
    mul_le_mul h3 (by push_cast; linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h5 := mul_le_mul h4 h1 h2.le (by positivity)
  refine le_trans (le_of_eq ?_) h5
  rw [hks']; ring

end Main

end GaussianSharpPrice
