import PriceOfLearning.DiscreteLowerBound

/-!
# A controller for the Gaussian sensor

An explicit causal measurable controller for observations `N(-H(level - m), v)`, with safety, liveness and
completion bounds.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open DiscreteLowerBound (GEx GPr GViolated ind cdwell)

namespace GaussianController

variable (H : ℤ → ℝ) (v : ℝ≥0) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S M k : ℕ) (p : ℝ)

def capRef (Δ s1 : ℕ) (r : ℤ) : ℤ := min r s1 - Δ

/-- Log likelihood ratio (reference : tested) of observation `y` at relative level `r`. -/
noncomputable def llr (r : ℤ) (y : ℝ) : ℝ := (H r - H (ρ r)) / v * (y + (H (ρ r) + H r) / 2)

noncomputable def info (r : ℤ) : ℝ := (H r - H (ρ r)) ^ 2 / (2 * v)

noncomputable def J (t : ℕ) : ℝ := ∑ r ∈ range t, info H v ρ r

structure St where
  j : ℕ
  c : ℕ
  Sl : ℕ → ℝ
  x : ℕ → Prop
  acc : ℕ → ℝ

open Classical in
/-- Least unexcluded type (`M` if there is none below `M`). -/
noncomputable def mhat (x : ℕ → Prop) : ℕ :=
  Nat.find (p := fun a => ¬ x a ∨ a = M) ⟨M, Or.inr rfl⟩

/-- Required number of steps at level `j`. -/
noncomputable def tau (x : ℕ → Prop) (j : ℕ) : ℕ :=
  max k (κ (min ((j:ℤ) - mhat M x) ((S:ℤ) - 1)))

open Classical in
noncomputable def step (s : St) (b : ℝ) : St :=
  let Sl' := fun a : ℕ => s.Sl a + llr H v ρ ((s.j:ℤ) - a) b
  let x' := fun a : ℕ => s.x a ∨ Real.log (1/p) ≤ Sl' a
  let acc' := fun a : ℕ => s.acc a + info H v ρ ((s.j:ℤ) - a)
  if tau κ S M k x' s.j ≤ s.c + 1 then ⟨s.j + 1, 0, Sl', x', acc'⟩
  else ⟨s.j, s.c + 1, Sl', x', acc'⟩

noncomputable def st (l : List ℝ) : St :=
  l.foldl (step H v κ ρ S M k p) ⟨0, 0, fun _ => 0, fun _ => False, fun _ => 0⟩

def hist (z : ℕ → ℝ) (n : ℕ) : List ℝ := List.ofFn (fun i : Fin n => z i)

/-- The controller: level at step `n`, a function of the first `n` observations. -/
noncomputable def glev (_ : Unit) (n : ℕ) (z : ℕ → ℝ) : ℕ := (st H v κ ρ S M k p (hist z n)).j

local notation "ST" => st H v κ ρ S M k p
local notation "T" => tau κ S M k
local notation "LEV" => glev H v κ ρ S M k p

lemma st_append (l : List ℝ) (b : ℝ) : ST (l ++ [b]) = step H v κ ρ S M k p (ST l) b := by
  unfold st; rw [List.foldl_append]; rfl

lemma st_Sl (l : List ℝ) (b : ℝ) (a : ℕ) :
    (ST (l ++ [b])).Sl a = (ST l).Sl a + llr H v ρ (((ST l).j:ℤ) - a) b := by
  rw [st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_x (l : List ℝ) (b : ℝ) (a : ℕ) :
    (ST (l ++ [b])).x a ↔ (ST l).x a ∨ Real.log (1/p) ≤ (ST (l ++ [b])).Sl a := by
  rw [st_Sl, st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_acc (l : List ℝ) (b : ℝ) (a : ℕ) :
    (ST (l ++ [b])).acc a = (ST l).acc a + info H v ρ (((ST l).j:ℤ) - a) := by
  rw [st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_step (l : List ℝ) (b : ℝ) :
    (T (ST (l ++ [b])).x (ST l).j ≤ (ST l).c + 1 ∧
        (ST (l ++ [b])).j = (ST l).j + 1 ∧ (ST (l ++ [b])).c = 0) ∨
      (¬ T (ST (l ++ [b])).x (ST l).j ≤ (ST l).c + 1 ∧
        (ST (l ++ [b])).j = (ST l).j ∧ (ST (l ++ [b])).c = (ST l).c + 1) := by
  rw [st_append]; unfold step; dsimp only
  split_ifs with h
  · exact Or.inl ⟨h, rfl, rfl⟩
  · exact Or.inr ⟨h, rfl, rfl⟩

lemma st_mono (l t : List ℝ) : (ST l).j ≤ (ST (l ++ t)).j := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    refine ih.trans ?_
    rw [← List.append_assoc]
    rcases st_step H v κ ρ S M k p (l ++ t) b with h | h <;> omega

lemma x_mono (l t : List ℝ) (a : ℕ) (h : (ST l).x a) : (ST (l ++ t)).x a := by
  induction t using List.reverseRecOn with
  | nil => simpa
  | append_singleton t b ih =>
    rw [← List.append_assoc, st_x]; exact Or.inl ih

lemma x_take (l : List ℝ) {n n' : ℕ} (h : n ≤ n') (a : ℕ) (hx : (ST (l.take n)).x a) :
    (ST (l.take n')).x a := by
  have e : l.take n' = l.take n ++ (l.take n').drop n := by
    conv_lhs => rw [← List.take_append_drop n (l.take n')]
    rw [List.take_take, min_eq_left h]
  rw [e]; exact x_mono H v κ ρ S M k p _ _ a hx

lemma mhat_le {x : ℕ → Prop} {a : ℕ} (h : ¬ x a) : mhat M x ≤ a := by
  classical
  exact Nat.find_le (Or.inl h)

lemma mhat_mono {x y : ℕ → Prop} (h : ∀ a, x a → y a) : mhat M x ≤ mhat M y := by
  classical
  have hy : ¬ y (mhat M y) ∨ mhat M y = M :=
    Nat.find_spec (p := fun a => ¬ y a ∨ a = M) ⟨M, Or.inr rfl⟩
  refine Nat.find_le (hy.imp (fun h1 hx => h1 (h _ hx)) id)

lemma tau_anti (hκ : Monotone κ) {x y : ℕ → Prop} (h : ∀ a, x a → y a) (j : ℕ) :
    T y j ≤ T x j := by
  unfold tau
  have := mhat_mono M h
  exact max_le_max le_rfl (hκ (min_le_min (by omega) le_rfl))

/-- Dwell along a list, at horizon equal to its length. -/
noncomputable def dw (l : List ℝ) (j : ℕ) : ℕ := cdwell (fun i => (ST (l.take i)).j) l.length j

lemma dw_append (l : List ℝ) (b : ℝ) (j : ℕ) :
    dw H v κ ρ S M k p (l ++ [b]) j
      = dw H v κ ρ S M k p l j + if (ST l).j = j then 1 else 0 := by
  unfold dw cdwell
  rw [List.length_append, List.length_singleton, Finset.card_filter, Finset.card_filter,
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have e := List.take_append_of_le_length (l₂ := [b]) (Finset.mem_range.1 hi).le
    simp only [e]
  · have e : (l ++ [b]).take l.length = l := List.take_left
    simp only [e]

/-- The structural invariant of the controller. -/
structure Inv (l : List ℝ) : Prop where
  cur : (ST l).c = dw H v κ ρ S M k p l (ST l).j
  lt : (ST l).c < T (ST l).x (ST l).j
  fut : ∀ j, (ST l).j < j → dw H v κ ρ S M k p l j = 0
  past : ∀ j < (ST l).j, ∃ n < l.length,
    dw H v κ ρ S M k p l j ≤ T (ST (l.take n)).x j ∧ (ST (l.take n)).j = j ∧
    T (ST (l.take (n+1))).x j ≤ dw H v κ ρ S M k p l j
  len : l.length = ∑ j ∈ range (ST l).j, dw H v κ ρ S M k p l j + (ST l).c

lemma inv (hκ : Monotone κ) (hk : 1 ≤ k) (l : List ℝ) : Inv H v κ ρ S M k p l := by
  have hT : ∀ x j, 0 < T x j := fun x j => lt_of_lt_of_le hk (le_max_left _ _)
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : ∀ j, dw H v κ ρ S M k p [] j = 0 := fun j => by simp [dw, cdwell]
    refine ⟨?_, hT _ _, fun j _ => h0 j, fun j hj => ?_, ?_⟩
    · rw [h0]; rfl
    · exact absurd hj (Nat.not_lt_zero j)
    · show 0 = ∑ j ∈ range 0, _ + 0
      simp
  | append_singleton l b ih =>
    have hxm : ∀ a, (ST l).x a → (ST (l ++ [b])).x a := fun a h =>
      x_mono H v κ ρ S M k p l [b] a h
    have hda := dw_append H v κ ρ S M k p l b
    have hlen : (l ++ [b]).length = l.length + 1 := by simp
    have htake : ∀ n ≤ l.length, (l ++ [b]).take n = l.take n := fun n hn =>
      List.take_append_of_le_length hn
    have hfull : (l ++ [b]).take (l.length + 1) = l ++ [b] :=
      List.take_of_length_le (by simp)
    have hcur : dw H v κ ρ S M k p (l ++ [b]) (ST l).j = (ST l).c + 1 := by
      rw [hda, if_pos rfl, ih.cur]
    have hold : ∀ j, j ≠ (ST l).j →
        dw H v κ ρ S M k p (l ++ [b]) j = dw H v κ ρ S M k p l j := fun j hj => by
      rw [hda, if_neg (Ne.symm hj), add_zero]
    have hsum : ∑ j ∈ range (ST l).j, dw H v κ ρ S M k p (l ++ [b]) j
        = ∑ j ∈ range (ST l).j, dw H v κ ρ S M k p l j :=
      sum_congr rfl (fun j hj => hold j (ne_of_lt (mem_range.1 hj)))
    have hpast : ∀ j < (ST l).j, ∃ n < (l ++ [b]).length,
        dw H v κ ρ S M k p (l ++ [b]) j ≤ T (ST ((l ++ [b]).take n)).x j ∧
        (ST ((l ++ [b]).take n)).j = j ∧
        T (ST ((l ++ [b]).take (n+1))).x j ≤ dw H v κ ρ S M k p (l ++ [b]) j := by
      intro j hj
      obtain ⟨n, hn, h1, h2, h3⟩ := ih.past j hj
      refine ⟨n, by omega, ?_⟩
      rw [hold j (ne_of_lt hj), htake n hn.le, htake (n+1) hn]
      exact ⟨h1, h2, h3⟩
    rcases st_step H v κ ρ S M k p l b with ⟨h, hj, hc⟩ | ⟨h, hj, hc⟩
    · have hnext : dw H v κ ρ S M k p (l ++ [b]) ((ST l).j + 1) = 0 := by
        rw [hold _ (by omega), ih.fut _ (by omega)]
      refine ⟨by rw [hj, hc, hnext], by rw [hc]; exact hT _ _, ?_, ?_, ?_⟩
      · intro j hjj
        rw [hj] at hjj
        rw [hold j (by omega), ih.fut j (by omega)]
      · intro j hjj
        rw [hj] at hjj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hjj with h' | h'
        · exact hpast j h'
        · subst h'
          refine ⟨l.length, by omega, ?_⟩
          rw [hcur, htake _ le_rfl, List.take_length, hfull]
          exact ⟨ih.lt, rfl, h⟩
      · rw [hj, hc, sum_range_succ, hsum, hcur, hlen]
        have := ih.len; omega
    · refine ⟨by rw [hj, hc, hcur], by rw [hj, hc]; omega, ?_, by rw [hj]; exact hpast, ?_⟩
      · intro j hjj
        rw [hj] at hjj
        rw [hold j (by omega), ih.fut j hjj]
      · rw [hj, hc, hsum, hlen]
        have := ih.len; omega

/-! ### Information collected and completion -/

lemma acc_ge (hκ : Monotone κ) (hk : 1 ≤ k) (a : ℕ) (l : List ℝ) :
    ∑ j ∈ range (ST l).j, (dw H v κ ρ S M k p l j : ℝ) * info H v ρ ((j:ℤ) - a)
      + (ST l).c * info H v ρ (((ST l).j:ℤ) - a) ≤ (ST l).acc a := by
  induction l using List.reverseRecOn with
  | nil =>
    show ∑ j ∈ range 0, _ + ((0:ℕ):ℝ) * _ ≤ (0:ℝ)
    simp
  | append_singleton l b ih =>
    have I := inv H v κ ρ S M k p hκ hk l
    have hcur : dw H v κ ρ S M k p (l ++ [b]) (ST l).j = (ST l).c + 1 := by
      rw [dw_append, if_pos rfl, I.cur]
    have hsum : ∑ j ∈ range (ST l).j,
          (dw H v κ ρ S M k p (l ++ [b]) j : ℝ) * info H v ρ ((j:ℤ) - a)
        = ∑ j ∈ range (ST l).j, (dw H v κ ρ S M k p l j : ℝ) * info H v ρ ((j:ℤ) - a) :=
      sum_congr rfl (fun j hj => by
        rw [dw_append, if_neg (ne_of_gt (mem_range.1 hj)), add_zero])
    rw [st_acc]
    rcases st_step H v κ ρ S M k p l b with ⟨-, hj, hc⟩ | ⟨-, hj, hc⟩
    · rw [hj, hc, sum_range_succ, hsum, hcur]
      push_cast
      linarith
    · rw [hj, hc, hsum]
      push_cast
      linarith

/-- On reaching level `j`, type `a ≤ j` has collected at least `k J(j-a)`. -/
lemma acc_level (hκ : Monotone κ) (hk : 1 ≤ k)
    (a j : ℕ) (haj : a ≤ j) (l : List ℝ) (hl : (ST l).j = j) :
    (k:ℝ) * J H v ρ (j - a) ≤ (ST l).acc a := by
  have I := inv H v κ ρ S M k p hκ hk l
  have hi : ∀ r, 0 ≤ info H v ρ r := fun r => div_nonneg (sq_nonneg _) (by positivity)
  refine le_trans ?_ (acc_ge H v κ ρ S M k p hκ hk a l)
  rw [hl]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hi _)))
  have h1 : ∑ x ∈ range j, (k:ℝ) * info H v ρ ((x:ℤ) - a)
      ≤ ∑ x ∈ range j, (dw H v κ ρ S M k p l x : ℝ) * info H v ρ ((x:ℤ) - a) := by
    refine sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right ?_ (hi _))
    obtain ⟨n, -, -, -, h3⟩ := I.past x (by rw [hl]; exact mem_range.1 hx)
    exact_mod_cast le_trans (le_max_left _ _) h3
  refine le_trans ?_ h1
  have e : j = a + (j - a) := by omega
  conv_rhs => rw [e, sum_range_add]
  have h2 : ∑ x ∈ range (j - a), (k:ℝ) * info H v ρ (((a + x : ℕ):ℤ) - a)
      = (k:ℝ) * J H v ρ (j - a) := by
    unfold J; rw [mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    congr 2; push_cast; ring
  rw [h2]
  exact le_add_of_nonneg_left (sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hi _)))

/-- The controller is at level `j` at a time when its least unexcluded type is `≤ j - s1`. -/
def BadLev (s1 j : ℕ) (o : List ℝ) : Prop :=
  ∃ n ≤ o.length, (ST (o.take n)).j = j ∧ mhat M (ST (o.take n)).x + s1 ≤ j

open Classical in
noncomputable def nbad (s1 m : ℕ) (o : List ℝ) : ℕ :=
  ((range (m+S)).filter (fun j => BadLev H v κ ρ S M k p s1 j o)).card

open Classical in
/-- **Completion, pathwise.** -/
theorem finished_of_le (hκ : Monotone κ) (hk : 1 ≤ k) (s1 m : ℕ) (hkap : κ ((s1:ℤ) - 1) ≤ k)
    (o : List ℝ)
    (h : k * (m+S) + κ ((S:ℤ) - 1) * nbad H v κ ρ S M k p s1 m o ≤ o.length) :
    m + S ≤ (ST o).j := by
  by_contra hlt
  rw [not_le] at hlt
  have I := inv H v κ ρ S M k p hκ hk o
  set K := κ ((S:ℤ) - 1) with hK
  have hb : ∀ j n, n ≤ o.length → (ST (o.take n)).j = j →
      T (ST (o.take n)).x j ≤ k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0) := by
    intro j n hn hj
    split_ifs with hbad
    · rw [mul_one]
      refine max_le (Nat.le_add_right _ _) (le_trans ?_ (Nat.le_add_left _ _))
      exact hκ (min_le_right _ _)
    · rw [mul_zero, add_zero]
      refine max_le le_rfl (le_trans (hκ ?_) hkap)
      have : ¬ mhat M (ST (o.take n)).x + s1 ≤ j := fun h => hbad ⟨n, hn, hj, h⟩
      refine le_trans (min_le_left _ _) ?_
      omega
  have hpast : ∀ j ∈ range (ST o).j,
      dw H v κ ρ S M k p o j ≤ k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0) := by
    intro j hj
    obtain ⟨n, hn, h1, h2, -⟩ := I.past j (mem_range.1 hj)
    exact h1.trans (hb j n hn.le h2)
  have hcur : (ST o).c < k + K *
      (if BadLev H v κ ρ S M k p s1 (ST o).j o then 1 else 0) := by
    refine lt_of_lt_of_le I.lt ?_
    have := hb (ST o).j o.length le_rfl (by rw [List.take_length])
    rwa [List.take_length] at this
  have h1 : o.length < ∑ j ∈ range ((ST o).j + 1),
      (k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0)) := by
    rw [sum_range_succ]
    have := sum_le_sum hpast
    have := I.len
    omega
  have h2 : ∑ j ∈ range ((ST o).j + 1),
        (k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0))
      ≤ ∑ j ∈ range (m+S), (k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0)) :=
    sum_le_sum_of_subset (range_mono hlt)
  have h3 : ∑ j ∈ range (m+S), (k + K * (if BadLev H v κ ρ S M k p s1 j o then 1 else 0))
      = k * (m+S) + K * nbad H v κ ρ S M k p s1 m o := by
    unfold nbad
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, card_filter, mul_comm k]
  omega

/-! ### The controller is admissible -/

lemma hist_succ (z : ℕ → ℝ) (n : ℕ) : hist z (n+1) = hist z n ++ [z n] := by
  unfold hist
  rw [List.ofFn_succ', List.concat_eq_append]; rfl

lemma hist_update (z : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    hist (Function.update z n y) (n+1) = hist z n ++ [y] := by
  rw [hist_succ, Function.update_self]
  congr 1
  unfold hist
  congr 1; funext i
  exact Function.update_of_ne (ne_of_lt i.isLt) _ _

lemma hist_take (z : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) : (hist z N).take n = hist z n := by
  induction N with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [hist_succ, List.take_append_of_le_length (by simp [hist]; omega), ih (by omega)]
    · subst h'; exact List.take_of_length_le (by simp [hist])

lemma hist_length (z : ℕ → ℝ) (n : ℕ) : (hist z n).length = n := by simp [hist]

lemma glev_causal (ω : Unit) (n : ℕ) (z z' : ℕ → ℝ) (h : ∀ i < n, z' i = z i) :
    LEV ω n z' = LEV ω n z := by
  have : hist z' n = hist z n := by
    unfold hist; congr 1; funext i; exact h i i.isLt
  unfold glev; rw [this]

lemma glev_mono (ω : Unit) (n : ℕ) (z : ℕ → ℝ) : LEV ω n z ≤ LEV ω (n+1) z := by
  unfold glev; rw [hist_succ]; exact st_mono H v κ ρ S M k p _ _

lemma meas_mhat (x : (ℕ → ℝ) → ℕ → Prop) (hx : ∀ a, MeasurableSet {z | x z a}) :
    Measurable (fun z => mhat M (x z)) := by
  classical
  unfold mhat
  refine measurable_find _ (fun a => ?_)
  have : {z : ℕ → ℝ | ¬ x z a ∨ a = M} = {z | x z a}ᶜ ∪ {_z | a = M} := by ext z; simp
  rw [this]; exact (hx a).compl.union (MeasurableSet.const _)

lemma meas_tau (x : (ℕ → ℝ) → ℕ → Prop) (hx : ∀ a, MeasurableSet {z | x z a})
    (j : (ℕ → ℝ) → ℕ) (hj : Measurable j) : Measurable (fun z => tau κ S M k (x z) (j z)) := by
  unfold tau
  exact (Measurable.of_discrete
    (f := fun q : ℕ × ℕ => max k (κ (min ((q.1:ℤ) - q.2) ((S:ℤ) - 1))))).comp
    (hj.prodMk (meas_mhat M x hx))

/-- Level, dwell count, log ratios and exclusion flags are measurable in the observations. -/
lemma meas_st (n : ℕ) :
    Measurable (fun z => (ST (hist z n)).j) ∧ Measurable (fun z => (ST (hist z n)).c)
      ∧ (∀ a, Measurable (fun z => (ST (hist z n)).Sl a))
      ∧ (∀ a, MeasurableSet {z | (ST (hist z n)).x a}) := by
  classical
  induction n with
  | zero =>
    refine ⟨?_, ?_, fun a => ?_, fun a => ?_⟩
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact MeasurableSet.const False
  | succ n ih =>
    obtain ⟨hj, hc, hS, hx⟩ := ih
    have hS' : ∀ a, Measurable (fun z => (ST (hist z (n+1))).Sl a) := by
      intro a
      simp only [hist_succ, st_Sl]
      refine (hS a).add ?_
      have hf : ∀ f : ℕ → ℝ, Measurable (fun z : ℕ → ℝ => f ((ST (hist z n)).j)) := fun f =>
        (Measurable.of_discrete (f := f)).comp hj
      unfold llr
      exact ((hf (fun i => (H ((i:ℤ) - a) - H (ρ ((i:ℤ) - a))) / v)).mul
        ((measurable_pi_apply n).add (hf (fun i => (H (ρ ((i:ℤ) - a)) + H ((i:ℤ) - a)) / 2))))
    have hx' : ∀ a, MeasurableSet {z | (ST (hist z (n+1))).x a} := by
      intro a
      have e : {z | (ST (hist z (n+1))).x a}
          = {z | (ST (hist z n)).x a} ∪ {z | Real.log (1/p) ≤ (ST (hist z (n+1))).Sl a} := by
        ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, hist_succ, st_x]
      rw [e]; exact (hx a).union (measurableSet_le measurable_const (hS' a))
    have htj := meas_tau κ S M k (fun z => (ST (hist z (n+1))).x) hx'
      (fun z => (ST (hist z n)).j) hj
    have hgo : MeasurableSet {z | tau κ S M k (ST (hist z (n+1))).x ((ST (hist z n)).j)
        ≤ (ST (hist z n)).c + 1} :=
      measurableSet_le htj ((Measurable.of_discrete (f := fun i : ℕ => i + 1)).comp hc)
    have hstep : ∀ z, (ST (hist z (n+1))).j =
          (if tau κ S M k (ST (hist z (n+1))).x ((ST (hist z n)).j) ≤ (ST (hist z n)).c + 1
            then (ST (hist z n)).j + 1 else (ST (hist z n)).j)
        ∧ (ST (hist z (n+1))).c =
          (if tau κ S M k (ST (hist z (n+1))).x ((ST (hist z n)).j) ≤ (ST (hist z n)).c + 1
            then 0 else (ST (hist z n)).c + 1) := by
      intro z
      rw [hist_succ]
      rcases st_step H v κ ρ S M k p (hist z n) (z n) with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · rw [ite_eq_left h, ite_eq_left h]; exact ⟨h1, h2⟩
      · rw [ite_eq_right h, ite_eq_right h]; exact ⟨h1, h2⟩
    refine ⟨?_, ?_, hS', hx'⟩
    · simp only [fun z => (hstep z).1]
      exact Measurable.ite hgo ((Measurable.of_discrete (f := fun i : ℕ => i + 1)).comp hj) hj
    · simp only [fun z => (hstep z).2]
      exact Measurable.ite hgo measurable_const
        ((Measurable.of_discrete (f := fun i : ℕ => i + 1)).comp hc)

theorem measurable_glev (ω : Unit) (n : ℕ) : Measurable (LEV ω n) :=
  (meas_st H v κ ρ S M k p n).1

/-! ### Supermartingales for the Gaussian path law -/

lemma GEx_super (m : ℕ) (B : ℕ → (ℕ → ℝ) → ℝ≥0∞)
    (hB : ∀ n z, ∫⁻ y, B (n+1) (Function.update z n y)
      ∂(gaussianReal (-H ((LEV () n z : ℤ) - m)) v) ≤ B n z)
    (f : (ℕ → ℝ) → ℝ≥0∞) :
    ∀ d n z, (∀ z', (∀ i < n, z' i = z i) → f z' ≤ B (n+d) z') →
      GEx LEV H v () m d n z f ≤ B n z := by
  intro d
  induction d with
  | zero => intro n z h; exact h z (fun _ _ => rfl)
  | succ d ih =>
    intro n z h
    refine le_trans (lintegral_mono fun y => ?_) (hB n z)
    refine ih (n+1) _ (fun z' hz' => ?_)
    have e : n + 1 + d = n + (d+1) := by omega
    rw [e]
    refine h z' (fun i hi => ?_)
    rw [hz' i (by omega), Function.update_of_ne (by omega)]

lemma gauss_mgf (hv : v ≠ 0) (t a b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (exp (a * y + b)) ∂(gaussianReal t v)
      = ENNReal.ofReal (exp (b + t * a + v * a ^ 2 / 2)) := by
  have hint : Integrable (fun y => exp b * exp (a * y)) (gaussianReal t v) :=
    (integrable_exp_mul_gaussianReal a).const_mul _
  have e : ∀ y, exp (a * y + b) = exp b * exp (a * y) := fun y => by
    rw [← exp_add, add_comm]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun y => by positivity)),
    integral_const_mul]
  have hm : ∫ y, exp (a * y) ∂(gaussianReal t v) = exp (t * a + v * a ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := t) (v := v)) a
    simpa [mgf] using this
  rw [hm, ← exp_add, add_assoc]

/-- The one-step moment bound: `E exp(-s·llr) ≤ exp(-s(1-s)·info)` when the truth is at least as far
from the tested type as the reference. -/
lemma llr_mgf (hv : v ≠ 0) (s t : ℝ) (r : ℤ) (C : ℝ) (hs : 0 ≤ s) (hmono : H (ρ r) ≤ H r)
    (ht : -H (ρ r) ≤ t) :
    ∫⁻ y, ENNReal.ofReal (exp (C - s * llr H v ρ r y)) ∂(gaussianReal t v)
      ≤ ENNReal.ofReal (exp (C - s * (1 - s) * info H v ρ r)) := by
  have hv0 : (0:ℝ) < v := by
    have : 0 < v := pos_iff_ne_zero.2 hv
    exact_mod_cast this
  set d := H r - H (ρ r) with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have e : ∀ y, C - s * llr H v ρ r y
      = (-(s * d / v)) * y + (C - s * d / v * ((H (ρ r) + H r) / 2)) := fun y => by
    unfold llr; rw [← hd]; ring
  simp only [e]
  rw [gauss_mgf v hv]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have h1 : d / 2 ≤ t + (H (ρ r) + H r) / 2 := by rw [hd]; linarith
  have h2 : s * d / v * (d/2) ≤ s * d / v * (t + (H (ρ r) + H r) / 2) :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hs hd0) hv0.le)
  have e2 : C - s * (1 - s) * info H v ρ r
      = C - s * d / v * (d/2) + (v:ℝ) * (-(s * d / v)) ^ 2 / 2 := by
    unfold info; rw [← hd]
    have := hv0.ne'
    field_simp; ring
  rw [e2]; nlinarith

/-! ### Safety -/

open Classical in
/-- Ville: the true type is excluded with probability at most `p`. -/
theorem excluded_prob (hv : v ≠ 0) (hHm : Monotone H) (hρ : ∀ r, ρ r ≤ r) (hp : 0 < p) (m N : ℕ) :
    GEx LEV H v () m N 0 0 (fun z => ind ((ST (hist z N)).x m)) ≤ ENNReal.ofReal p := by
  set L := Real.log (1/p) with hL
  set B : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n z =>
    if (ST (hist z n)).x m then 1 else ENNReal.ofReal (exp ((ST (hist z n)).Sl m - L)) with hBd
  have hB : ∀ n z, ∫⁻ y, B (n+1) (Function.update z n y)
      ∂(gaussianReal (-H ((LEV () n z : ℤ) - m)) v) ≤ B n z := by
    intro n z
    set r : ℤ := ((ST (hist z n)).j:ℤ) - m with hr
    have er : ((LEV () n z : ℤ) - m) = r := rfl
    rw [er]
    by_cases hx : (ST (hist z n)).x m
    · have h1 : ∀ y, B (n+1) (Function.update z n y) = 1 := fun y => by
        refine ite_eq_left ?_
        rw [hist_update]; exact x_mono H v κ ρ S M k p _ [y] m hx
      have h2 : B n z = 1 := ite_eq_left hx
      simp [h1, h2]
    · have h2 : B n z = ENNReal.ofReal (exp ((ST (hist z n)).Sl m - L)) := ite_eq_right hx
      rw [h2]
      have h1 : ∀ y, B (n+1) (Function.update z n y)
          ≤ ENNReal.ofReal (exp (((ST (hist z n)).Sl m - L) - (-1) * llr H v ρ r y)) := by
        intro y
        have e : ((ST (hist z n)).Sl m - L) - (-1) * llr H v ρ r y
            = (ST (hist z n ++ [y])).Sl m - L := by rw [st_Sl, ← hr]; ring
        rw [e]
        simp only [hBd, hist_update]
        split_ifs with h
        · rw [st_x] at h
          rw [ENNReal.one_le_ofReal]
          exact one_le_exp (by have := h.resolve_left hx; linarith)
        · exact le_rfl
      refine (lintegral_mono h1).trans ?_
      have hv0 : (0:ℝ) < v := by
        have : 0 < v := pos_iff_ne_zero.2 hv
        exact_mod_cast this
      have e : ∀ y, ((ST (hist z n)).Sl m - L) - (-1) * llr H v ρ r y
          = ((H r - H (ρ r)) / v) * y
            + (((ST (hist z n)).Sl m - L) + (H r - H (ρ r)) / v * ((H (ρ r) + H r) / 2)) := fun y => by
        unfold llr; ring
      simp only [e]
      rw [gauss_mgf v hv]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq ?_))
      have := hv0.ne'
      field_simp; ring
  refine (GEx_super H v κ ρ S M k p m B hB _ N 0 0 (fun z _ => ?_)).trans (le_of_eq ?_)
  · rw [zero_add]; unfold ind; simp only [hBd]
    split_ifs <;> simp
  · have h0 : ¬ (ST (hist 0 0)).x m := fun h => h
    have h1 : (ST (hist 0 0)).Sl m = 0 := rfl
    show (if (ST (hist 0 0)).x m then (1:ℝ≥0∞) else ENNReal.ofReal (exp ((ST (hist 0 0)).Sl m - L)))
      = _
    rw [ite_eq_right h0, h1, zero_sub, exp_neg, hL, exp_log (one_div_pos.2 hp), one_div, inv_inv]

lemma dwell_hist (N j : ℕ) (z : ℕ → ℝ) :
    cdwell (fun i => LEV () i z) N j = dw H v κ ρ S M k p (hist z N) j := by
  unfold dw cdwell
  rw [hist_length]
  congr 1
  refine filter_congr (fun i hi => ?_)
  show (ST (hist z i)).j = j ↔ (ST ((hist z N).take i)).j = j
  rw [hist_take z (mem_range.1 hi).le]

/-- **Safety**: for every type, horizon, reference and baseline choice, `P_m(violated) ≤ p`. -/
theorem safety (hv : v ≠ 0) (hHm : Monotone H) (hρ : ∀ r, ρ r ≤ r) (hκ : Monotone κ) (hk : 1 ≤ k)
    (hp : 0 < p) (m N : ℕ) (hm : m ≤ M) :
    GPr LEV H v N (fun _ => 1) m (fun ω z => ind (GViolated LEV N κ S m ω z))
      ≤ ENNReal.ofReal p := by
  classical
  unfold GPr
  rw [Fintype.sum_unique, one_mul]
  refine le_trans (DiscreteLowerBound.GEx_mono LEV H v _ m N 0 0 _ _ (fun z => ?_))
    (excluded_prob H v κ ρ S M k p hv hHm hρ hp m N)
  change ind (GViolated LEV N κ S m () z) ≤ ind ((ST (hist z N)).x m)
  unfold ind
  by_cases hx : (ST (hist z N)).x m
  · rw [ite_eq_left hx]; split_ifs <;> simp
  rw [ite_eq_right hx, ite_eq_right]
  rintro ⟨j, hjS, hjf, hd⟩
  rw [dwell_hist] at hd
  change j < (ST (hist z N)).j at hjf
  obtain ⟨n, hn, -, -, h3⟩ := (inv H v κ ρ S M k p hκ hk (hist z N)).past j hjf
  have hxn : ¬ (ST ((hist z N).take (n+1))).x m := fun h => by
    have := x_take H v κ ρ S M k p (hist z N) (n := n+1) (n' := (hist z N).length) hn m h
    rw [List.take_length] at this; exact hx this
  have h1 := mhat_le M (x := (ST ((hist z N).take (n+1))).x) hxn
  have h2 : κ ((j:ℤ) - m) ≤ T (ST ((hist z N).take (n+1))).x j :=
    le_trans (hκ (le_min (by omega) (by omega))) (le_max_right _ _)
  omega

/-! ### Liveness -/

/-- At step `n` the controller is at a level satisfying `A`, type `a` is unexcluded and has collected
`need`. -/
def Late (a : ℕ) (A : ℕ → Prop) (need : ℝ) (l : List ℝ) : Prop :=
  ∃ n ≤ l.length, A (ST (l.take n)).j ∧ ¬ (ST (l.take n)).x a ∧ need ≤ (ST (l.take n)).acc a

open Classical in
lemma live_prob (hv : v ≠ 0) (hHm : Monotone H) (hρ : ∀ r, ρ r ≤ r) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) (hp1 : p < 1) (m a N jm : ℕ)
    (htruth : ∀ j : ℕ, j ≤ jm → (j:ℤ) - m ≤ ρ ((j:ℤ) - a)) (need : ℝ) :
    GEx LEV H v () m N 0 0 (fun z => ind (Late H v κ ρ S M k p a (fun j => j ≤ jm) need (hist z N)))
      ≤ ENNReal.ofReal (exp (s * Real.log (1/p) - s * (1 - s) * need)) := by
  set L := Real.log (1/p) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hp]; linarith)
  set E := Late H v κ ρ S M k p a (fun j => j ≤ jm) need with hE
  set φ : List ℝ → ℝ := fun l =>
    exp (s * L - s * (ST l).Sl a + s * (1-s) * ((ST l).acc a - need)) with hφ
  set B : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n z =>
    if E (hist z n) then 1 else if jm < (ST (hist z n)).j then 0 else if (ST (hist z n)).x a then 0
    else ENNReal.ofReal (φ (hist z n)) with hBd
  have hs' : 0 ≤ s * (1-s) := mul_nonneg hs.le (by linarith)
  -- an unexcluded type has log ratio below `L`
  have hlt : ∀ l, ¬ (ST l).x a → (ST l).Sl a ≤ L := by
    intro l hx
    induction l using List.reverseRecOn with
    | nil => exact hL0.le
    | append_singleton l b _ =>
      rw [st_x, not_or, not_le] at hx
      exact hx.2.le
  have h1φ : ∀ l, ¬ (ST l).x a → need ≤ (ST l).acc a → 1 ≤ φ l := by
    intro l hx hn
    refine one_le_exp ?_
    have h1 := mul_le_mul_of_nonneg_left (hlt l hx) hs.le
    have h2 := mul_nonneg hs' (sub_nonneg.2 hn)
    linarith
  have hEapp : ∀ l b, E (l ++ [b]) ↔
      E l ∨ ((ST (l ++ [b])).j ≤ jm ∧ ¬ (ST (l ++ [b])).x a
        ∧ need ≤ (ST (l ++ [b])).acc a) := by
    intro l b
    constructor
    · rintro ⟨n, hn, h⟩
      rw [List.length_append, List.length_singleton] at hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hn) with h' | h'
      · have hn' : n ≤ l.length := by omega
        rw [List.take_append_of_le_length hn'] at h
        exact Or.inl ⟨n, hn', h⟩
      · rw [List.take_of_length_le (by simp; omega)] at h
        exact Or.inr h
    · rintro (⟨n, hn, h⟩ | h)
      · refine ⟨n, by simp; omega, ?_⟩
        rwa [List.take_append_of_le_length hn]
      · exact ⟨(l ++ [b]).length, le_rfl, by rwa [List.take_length]⟩
  have hB : ∀ n z, ∫⁻ y, B (n+1) (Function.update z n y)
      ∂(gaussianReal (-H ((LEV () n z : ℤ) - m)) v) ≤ B n z := by
    intro n z
    set l := hist z n with hl
    have er : ((LEV () n z : ℤ) - m) = ((ST l).j:ℤ) - m := rfl
    rw [er]
    have eu : ∀ y, hist (Function.update z n y) (n+1) = l ++ [y] := fun y => hist_update z n y
    by_cases hEl : E l
    · have h1 : ∀ y, B (n+1) (Function.update z n y) = 1 := fun y => by
        refine ite_eq_left ?_
        rw [eu]; exact (hEapp l y).2 (Or.inl hEl)
      have h2 : B n z = 1 := ite_eq_left hEl
      simp [h1, h2]
    have hzero : (∀ y, ¬ E (l ++ [y]) ∧ (jm < (ST (l ++ [y])).j ∨ (ST (l ++ [y])).x a)) →
        ∫⁻ y, B (n+1) (Function.update z n y) ∂(gaussianReal (-H (((ST l).j:ℤ) - m)) v)
          ≤ B n z := by
      intro h
      have h1 : ∀ y, B (n+1) (Function.update z n y) = 0 := fun y => by
        simp only [hBd, eu, if_neg (h y).1]
        rcases (h y).2 with h' | h'
        · simp only [if_pos h']
        · simp only [if_pos h', ite_self]
      simp [h1]
    by_cases hfar : jm < (ST l).j
    · refine hzero (fun y => ?_)
      have hfar' : jm < (ST (l ++ [y])).j := lt_of_lt_of_le hfar (st_mono H v κ ρ S M k p l [y])
      refine ⟨fun h => ?_, Or.inl hfar'⟩
      rcases (hEapp l y).1 h with h | h
      · exact hEl h
      · exact absurd h.1 (not_le.2 hfar')
    rw [not_lt] at hfar
    by_cases hx : (ST l).x a
    · refine hzero (fun y => ?_)
      have hx' := x_mono H v κ ρ S M k p l [y] a hx
      refine ⟨fun h => ?_, Or.inr hx'⟩
      rcases (hEapp l y).1 h with h | h
      · exact hEl h
      · exact h.2.1 hx'
    have h2 : B n z = ENNReal.ofReal (φ l) := by
      show (if E l then (1:ℝ≥0∞) else if jm < (ST l).j then 0 else if (ST l).x a then 0
        else ENNReal.ofReal (φ l)) = _
      rw [ite_eq_right hEl, ite_eq_right (not_lt.2 hfar), ite_eq_right hx]
    rw [h2]
    set r : ℤ := ((ST l).j:ℤ) - a with hr
    set C := s * L - s * (ST l).Sl a + s * (1-s) * ((ST l).acc a - need)
      + s * (1-s) * info H v ρ r with hC
    have hb : ∀ y, B (n+1) (Function.update z n y)
        ≤ ENNReal.ofReal (exp (C - s * llr H v ρ r y)) := by
      intro y
      have e : exp (C - s * llr H v ρ r y) = φ (l ++ [y]) := by
        simp only [hφ, st_Sl, st_acc, ← hr, hC]; congr 1; ring
      rw [e]
      simp only [hBd, eu]
      split_ifs with h5
      · rcases (hEapp l y).1 h5 with h | h
        · exact absurd h hEl
        · rw [ENNReal.one_le_ofReal]; exact h1φ _ h.2.1 h.2.2
      · exact zero_le
      · exact zero_le
      · exact le_rfl
    refine (lintegral_mono hb).trans ?_
    have htr : -H (ρ r) ≤ -H (((ST l).j:ℤ) - m) := neg_le_neg (hHm (htruth _ hfar))
    refine (llr_mgf H v ρ hv s _ r C hs.le (hHm (hρ r)) htr).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    show exp (C - s * (1 - s) * info H v ρ r) = exp _
    rw [hC, add_sub_cancel_right]
  refine (GEx_super H v κ ρ S M k p m B hB _ N 0 0 (fun z _ => ?_)).trans ?_
  · rw [zero_add]; unfold ind; simp only [hBd]
    split_ifs <;> simp
  · have h0 : φ [] = exp (s * L - s * (1 - s) * need) := by
      show exp (s * L - s * 0 + s * (1-s) * (0 - need)) = _
      congr 1; ring
    have e0 : hist 0 0 = [] := rfl
    simp only [hBd, e0]
    rw [ite_eq_right (show ¬ jm < (ST []).j from Nat.not_lt_zero _),
      ite_eq_right (show ¬ (ST []).x a from id), h0]
    split_ifs with h
    · obtain ⟨n, hn, -, -, h2⟩ := h
      have : ([] : List ℝ).take n = [] := by simp
      rw [this] at h2
      rw [ENNReal.one_le_ofReal, ← h0]
      exact h1φ [] id h2
    · exact le_rfl

local notation "STc" Δ:max s1:max => st H v κ (capRef Δ s1) S M k p
local notation "LEVc" Δ:max s1:max => glev H v κ (capRef Δ s1) S M k p

/-- **Liveness.**  Truth `m ≥ a + Δ`; the event that at some step the controller is at level
`j ≤ m + s1 - Δ` while `a` is unexcluded.  Any exponent `s ∈ (0,1]`; `s = 1/2` gives
`exp(-k J / 4) / sqrt p` with `J = Σ (H-H')²/(2v)`. -/
theorem liveness (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (s : ℝ) (hs : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) (hp1 : p < 1) (s1 Δ m a j N : ℕ) (ham : a + Δ ≤ m)
    (haj : a ≤ j) (hj : j + Δ ≤ m + s1) :
    GPr (LEVc Δ s1) H v N (fun _ => 1) m (fun _ z => ind (∃ n ≤ N,
        (LEVc Δ s1) () n z = j ∧ ¬ ((STc Δ s1) (hist z n)).x a))
      ≤ ENNReal.ofReal (exp (s * Real.log (1/p)
          - s * (1 - s) * ((k:ℝ) * J H v (capRef Δ s1) (j - a)))) := by
  classical
  unfold GPr
  rw [Fintype.sum_unique, one_mul]
  refine le_trans (DiscreteLowerBound.GEx_mono _ H v _ m N 0 0 _ _ (fun z => ?_))
    (live_prob H v κ (capRef Δ s1) S M k p hv hHm (fun r => by unfold capRef; omega) s hs hs1 hp hp1
      m a N j (fun j' hj' => by unfold capRef; omega) _)
  beta_reduce
  unfold ind
  by_cases h1 : ∃ n ≤ N, (LEVc Δ s1) () n z = j ∧ ¬ ((STc Δ s1) (hist z n)).x a
  swap
  · rw [ite_eq_right h1]; exact zero_le
  have h2 : Late H v κ (capRef Δ s1) S M k p a (fun j' => j' ≤ j)
      ((k:ℝ) * J H v (capRef Δ s1) (j - a)) (hist z N) := by
    obtain ⟨n, hn, hj', hx⟩ := h1
    refine ⟨n, by rw [hist_length]; exact hn, ?_⟩
    rw [hist_take z hn]
    exact ⟨le_of_eq hj', hx, acc_level H v κ (capRef Δ s1) S M k p hκ hk a j haj _ hj'⟩
  rw [ite_eq_left h1, ite_eq_left h2]

/-! ### Expected number of bad levels and completion -/

lemma meas_BadLev (s1 j N : ℕ) :
    MeasurableSet {z : ℕ → ℝ | BadLev H v κ ρ S M k p s1 j (hist z N)} := by
  have e : {z : ℕ → ℝ | BadLev H v κ ρ S M k p s1 j (hist z N)}
      = ⋃ n ∈ range (N+1), {z | (ST (hist z n)).j = j ∧ mhat M (ST (hist z n)).x + s1 ≤ j} := by
    ext z
    simp only [BadLev, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop, hist_length]
    constructor
    · rintro ⟨n, hn, h⟩
      rw [hist_take z hn] at h; exact ⟨n, by omega, h⟩
    · rintro ⟨n, hn, h⟩
      refine ⟨n, by omega, ?_⟩
      rwa [hist_take z (by omega : n ≤ N)]
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable _) (fun n _ => ?_)
  obtain ⟨hj, -, -, hx⟩ := meas_st H v κ ρ S M k p n
  have hm : Measurable (fun z => mhat M (ST (hist z n)).x) :=
    meas_mhat M (fun z => (ST (hist z n)).x) hx
  exact (hj (MeasurableSet.singleton j)).inter
    (hm (MeasurableSet.of_discrete (s := {h : ℕ | h + s1 ≤ j})))

/-- Probability of a bad level well below the truth. -/
theorem bad_prob (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (s : ℝ) (hs : 0 < s)
    (hs1 : s < 1) (hp : 0 < p) (hp1 : p < 1) (Δ m j N s1 : ℕ) (hm : m ≤ M)
    (hj : j + Δ < m + s1) (c ι : ℝ) (hι : 0 < ι) (hinfo : ι ≤ info H v (capRef Δ s1) s1)
    (hJ : (1 + c) * Real.log (1/p) ≤ (1 - s) * ((k:ℝ) * J H v (capRef Δ s1) s1)) :
    GEx (LEVc Δ s1) H v () m N 0 0
        (fun z => ind (BadLev H v κ (capRef Δ s1) S M k p s1 j (hist z N)))
      ≤ ENNReal.ofReal (exp (-(s * c * Real.log (1/p))) / (1 - exp (-(s * (1-s) * (k * ι))))) := by
  classical
  set L := Real.log (1/p) with hL
  set q := exp (-(s * (1-s) * (k * ι))) with hq
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hs' : 0 < s * (1-s) := mul_pos hs (by linarith)
  have hq1 : q < 1 := exp_lt_one_iff.2 (by have := mul_pos hs' (mul_pos hk0 hι); linarith)
  have hq0 : 0 ≤ q := (exp_pos _).le
  set A := range (j + 1 - s1) with hA
  have hmem : ∀ a ∈ A, a + s1 ≤ j := fun a ha => by
    rw [hA, mem_range] at ha; omega
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun a z =>
    ind (∃ n ≤ N, (LEVc Δ s1) () n z = j ∧ ¬ ((STc Δ s1) (hist z n)).x a) with hf
  have hfm : ∀ a, Measurable (f a) := by
    intro a
    refine DiscreteLowerBound.measurable_ind {z | ∃ n ≤ N, (LEVc Δ s1) () n z = j
      ∧ ¬ ((STc Δ s1) (hist z n)).x a} ?_
    have e : {z : ℕ → ℝ | ∃ n ≤ N, (LEVc Δ s1) () n z = j ∧ ¬ ((STc Δ s1) (hist z n)).x a}
        = ⋃ n ∈ range (N+1), ({z | ((STc Δ s1) (hist z n)).j = j}
            ∩ {z | ((STc Δ s1) (hist z n)).x a}ᶜ) := by
      ext z
      simp only [glev, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop, Set.mem_inter_iff,
        Set.mem_compl_iff, Nat.lt_succ_iff]
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable _) (fun n _ => ?_)
    obtain ⟨hj', -, -, hx⟩ := meas_st H v κ (capRef Δ s1) S M k p n
    exact (hj' (MeasurableSet.singleton j)).inter (hx a).compl
  have hsum : ∀ F : Finset ℕ, GEx (LEVc Δ s1) H v () m N 0 0 (fun z => ∑ a ∈ F, f a z)
      = ∑ a ∈ F, GEx (LEVc Δ s1) H v () m N 0 0 (f a) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 0 (fun _ _ => rfl)
    | insert a F ha ih =>
      simp only [sum_insert ha]
      rw [← ih]
      exact DiscreteLowerBound.GEx_add _ H v hv (measurable_glev H v κ (capRef Δ s1) S M k p) _ _ _ _ _ _ _
        (hfm a)
  have h1 : GEx (LEVc Δ s1) H v () m N 0 0
        (fun z => ind (BadLev H v κ (capRef Δ s1) S M k p s1 j (hist z N)))
      ≤ ∑ a ∈ A, GEx (LEVc Δ s1) H v () m N 0 0 (f a) := by
    rw [← hsum]
    refine DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ _ (fun z => ?_)
    unfold ind
    split_ifs with h
    swap
    · exact zero_le
    obtain ⟨n, hn, hjn, hmh⟩ := h
    rw [hist_length] at hn
    rw [hist_take z hn] at hjn hmh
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
    exact (ite_eq_left (show ∃ n ≤ N, (LEVc Δ s1) () n z = j ∧ ¬ ((STc Δ s1) (hist z n)).x a from
      ⟨n, hn, hjn, hx⟩)).symm
  have h2 : ∀ a ∈ A, GEx (LEVc Δ s1) H v () m N 0 0 (f a)
      ≤ ENNReal.ofReal (exp (-(s * c * L)) * q ^ (j - s1 - a)) := by
    intro a ha
    have h3 := hmem a ha
    have h4 := liveness H v κ S M k p hv hHm hκ hk s hs hs1.le hp hp1 s1 Δ m a j N (by omega)
      (by omega) (by omega)
    unfold GPr at h4
    rw [Fintype.sum_unique, one_mul] at h4
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have hJt : J H v (capRef Δ s1) s1 + (j - s1 - a : ℕ) * ι ≤ J H v (capRef Δ s1) (j - a) := by
      have e : j - a = s1 + (j - s1 - a) := by omega
      unfold J
      rw [e, sum_range_add]
      refine add_le_add le_rfl ?_
      have hmono : ∀ t : ℕ, s1 ≤ t →
          info H v (capRef Δ s1) s1 ≤ info H v (capRef Δ s1) t := by
        intro t ht
        have e1 : capRef Δ s1 (t:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
        have e2 : capRef Δ s1 (s1:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
        unfold info; rw [e1, e2]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
        · exact sub_nonneg.2 (hHm (by omega))
        · exact sub_le_sub_right (hHm (by exact_mod_cast ht)) _
      have := card_nsmul_le_sum (range (j - s1 - a))
        (fun x => info H v (capRef Δ s1) ((s1 + x : ℕ):ℤ)) ι
        (fun x _ => hinfo.trans (hmono _ (Nat.le_add_right _ _)))
      rwa [card_range, nsmul_eq_mul] at this
    rw [hq, ← exp_nat_mul, ← exp_add, exp_le_exp]
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJt hk0.le) hs'.le
    have h6 := mul_le_mul_of_nonneg_left hJ hs.le
    nlinarith
  refine h1.trans ((sum_le_sum h2).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (exp_pos _).le (pow_nonneg hq0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sum, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have h6 : ∑ a ∈ A, q ^ (j - s1 - a) = ∑ t ∈ range (j + 1 - s1), q ^ t := by
    rw [hA, ← sum_range_reflect (fun t => q ^ t)]
    refine sum_congr rfl (fun a _ => ?_)
    congr 1; omega
  rw [h6, geom_sum_eq (ne_of_lt hq1), ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (j + 1 - s1)]) (by linarith)

/-- **Expected number of bad levels** (as the sum over levels of the probabilities of being bad). -/
theorem expected_bad_le (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1S : s1 ≤ S) (c ι : ℝ) (hι : 0 < ι) (hinfo : ι ≤ info H v (capRef Δ s1) s1)
    (hJ : (1 + c) * Real.log (1/p) ≤ (1 - s) * ((k:ℝ) * J H v (capRef Δ s1) s1)) :
    ∑ j ∈ range (m+S), GEx (LEVc Δ s1) H v () m N 0 0
        (fun z => ind (BadLev H v κ (capRef Δ s1) S M k p s1 j (hist z N)))
      ≤ ((S + Δ - s1 : ℕ) : ℝ≥0∞) + ((m + s1 - Δ : ℕ) : ℝ≥0∞)
          * ENNReal.ofReal (exp (-(s * c * Real.log (1/p)))
              / (1 - exp (-(s * (1-s) * (k * ι))))) := by
  classical
  set ε := ENNReal.ofReal (exp (-(s * c * Real.log (1/p)))
    / (1 - exp (-(s * (1-s) * (k * ι))))) with hε
  set j0 := m + s1 - Δ with hj0
  have h1 : ∀ j ∈ range (m+S), GEx (LEVc Δ s1) H v () m N 0 0
        (fun z => ind (BadLev H v κ (capRef Δ s1) S M k p s1 j (hist z N)))
      ≤ (if j < j0 then ε else 1) := by
    intro j _
    split_ifs with h
    · exact bad_prob H v κ S M k p hv hHm hκ hk s hs hs1 hp hp1 Δ m j N s1 hm (by omega)
        c ι hι hinfo hJ
    · refine le_trans (DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ (fun _ => 1) (fun z => ?_))
        (le_of_eq (DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 1 (fun _ _ => rfl)))
      unfold ind; split_ifs <;> simp
  refine (sum_le_sum h1).trans ?_
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, add_comm]
  refine add_le_add ?_ (mul_le_mul_left ?_ ε)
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

open Classical in
/-- **High-probability completion** (Markov). -/
theorem not_finished_le (hv : v ≠ 0) (hHm : Monotone H) (hκ : Monotone κ) (hk : 1 ≤ k) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1S : s1 ≤ S) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info H v (capRef Δ s1) s1)
    (hJ : (1 + c) * Real.log (1/p) ≤ (1 - s) * ((k:ℝ) * J H v (capRef Δ s1) s1))
    (hN : k * (m+S) < N) :
    GPr (LEVc Δ s1) H v N (fun _ => 1) m
        (fun ω z => ind ((LEVc Δ s1) ω N z < m + S))
      ≤ ENNReal.ofReal ((κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)))
          * (((S + Δ - s1 : ℕ) : ℝ≥0∞) + ((m + s1 - Δ : ℕ) : ℝ≥0∞)
            * ENNReal.ofReal (exp (-(s * c * Real.log (1/p)))
                / (1 - exp (-(s * (1-s) * (k * ι)))))) := by
  have hD : (0:ℝ) < (N:ℝ) - k * (m+S) := by
    have : ((k * (m+S) : ℕ) : ℝ) < (N:ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  set C := (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) hD.le
  refine le_trans ?_ (mul_le_mul_right
    (expected_bad_le H v κ S M k p hv hHm hκ hk s hs hs1 hp hp1 Δ m N s1 hm hs1S c ι hι hinfo hJ)
    (ENNReal.ofReal C))
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun j z =>
    ind (BadLev H v κ (capRef Δ s1) S M k p s1 j (hist z N)) with hf
  have hfm : ∀ j, Measurable (f j) := fun j =>
    DiscreteLowerBound.measurable_ind _ (meas_BadLev H v κ (capRef Δ s1) S M k p s1 j N)
  have hsum : ∀ F : Finset ℕ, GEx (LEVc Δ s1) H v () m N 0 0 (fun z => ∑ j ∈ F, f j z)
      = ∑ j ∈ F, GEx (LEVc Δ s1) H v () m N 0 0 (f j) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact DiscreteLowerBound.GEx_const _ H v hv _ _ _ _ _ _ 0 (fun _ _ => rfl)
    | insert a F ha ih =>
      simp only [sum_insert ha]
      rw [← ih]
      exact DiscreteLowerBound.GEx_add _ H v hv (measurable_glev H v κ (capRef Δ s1) S M k p) _ _ _ _ _ _ _
        (hfm a)
  rw [← hsum, ← DiscreteLowerBound.GEx_mul _ H v _ _ _ _ _ _ ENNReal.ofReal_ne_top]
  unfold GPr
  rw [Fintype.sum_unique, one_mul]
  refine DiscreteLowerBound.GEx_mono _ H v _ _ _ _ _ _ _ (fun z => ?_)
  beta_reduce
  by_cases h : (LEVc Δ s1) default N z < m + S
  swap
  · unfold ind; rw [ite_eq_right h]; exact zero_le
  set nb := nbad H v κ (capRef Δ s1) S M k p s1 m (hist z N) with hnb
  have hcount : ∑ j ∈ range (m+S), f j z = (nb : ℝ≥0∞) := by
    classical
    simp only [hf, ind, hnb, nbad]
    rw [sum_boole]
  have h1 : N < k * (m+S) + κ ((S:ℤ) - 1) * nb := by
    by_contra h2
    have := finished_of_le H v κ (capRef Δ s1) S M k p hκ hk s1 m hkap (hist z N)
      (by rw [hist_length, ← hnb]; exact Nat.le_of_not_lt h2)
    change (st H v κ (capRef Δ s1) S M k p (hist z N)).j < m + S at h
    omega
  have h2 : (N:ℝ) < k * (m+S) + κ ((S:ℤ) - 1) * nb := by exact_mod_cast h1
  have h3 : (1:ℝ) ≤ C * nb := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hD, one_mul]; linarith
  unfold ind
  rw [ite_eq_left h, hcount, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hC0,
    ENNReal.one_le_ofReal]
  exact h3

/-- **Non-vacuity.** -/
theorem nonvacuous : ∃ (H : ℤ → ℝ) (ρ : ℤ → ℤ), Monotone H ∧ (∀ r, ρ r ≤ r)
    ∧ ρ = capRef 2 1 ∧ (1:ℝ)/2 ≤ info H 1 ρ 1 := by
  refine ⟨fun r => if r < 0 then 0 else 1, capRef 2 1, fun a b hab => ?_,
    fun r => by unfold capRef; omega, rfl, ?_⟩
  · dsimp only; split_ifs <;> first | omega | norm_num
  · have : capRef 2 1 (1:ℤ) = -1 := by unfold capRef; norm_num
    simp [info, this]

end GaussianController
