import Mathlib

/-!
# Lower bounds in the discrete-time model

Levels are a grid of log-doses and types `m` a grid of log-sizes; type `m` at level `j` is at relative level
`j - m`. At each step an adaptive controller, randomised by a finite seed, chooses a level no lower than the last;
it may pause or jump. `κ r` is the least number of steps required at a level of relative position `r`. Type `m` is
violated if a level `j < m + S` is left too early, and finished at level `m + S`. Observations are Bernoulli with
success probability `θ (level - m)` or Gaussian with mean `-H (level - m)` and variance `v`. The changes of measure
are proved from the path law.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DiscreteLowerBound

/-! ### Two deterministic lemmas -/

/-- Abel summation: if every backward window of `n` has mean at most `k`, then so has every
average with nonincreasing nonnegative weights. -/
lemma window_bound (a w : ℕ → ℝ) (k : ℝ) (L : ℕ) (hw : Antitone w) (hw0 : ∀ v, 0 ≤ w v)
    (hwin : ∀ H, H ≤ L → ∑ v ∈ range H, a v ≤ k * H) :
    ∑ v ∈ range L, a v * w v ≤ k * ∑ v ∈ range L, w v := by
  have key : ∀ H, H ≤ L → (∑ v ∈ range H, (k - a v)) * w H ≤ ∑ v ∈ range H, (k - a v) * w v := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      intro hH
      have h1 := ih (by omega)
      have hD : 0 ≤ ∑ v ∈ range (H+1), (k - a v) := by
        have h2 := hwin (H+1) hH
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        have : k * ((H+1 : ℕ) : ℝ) = ((H+1 : ℕ) : ℝ) * k := mul_comm _ _
        linarith
      have h3 : w (H+1) ≤ w H := hw (Nat.le_succ H)
      calc (∑ v ∈ range (H+1), (k - a v)) * w (H+1)
          ≤ (∑ v ∈ range (H+1), (k - a v)) * w H := mul_le_mul_of_nonneg_left h3 hD
        _ = (∑ v ∈ range H, (k - a v)) * w H + (k - a H) * w H := by
              rw [sum_range_succ, add_mul]
        _ ≤ ∑ v ∈ range (H+1), (k - a v) * w v := by
              rw [sum_range_succ (fun v => (k - a v) * w v)]; linarith
  have h := key L le_rfl
  have hD : 0 ≤ ∑ v ∈ range L, (k - a v) := by
    have h2 := hwin L le_rfl
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have : k * (L:ℝ) = (L:ℝ) * k := mul_comm _ _
    linarith
  have h4 : 0 ≤ ∑ v ∈ range L, (k - a v) * w v := le_trans (mul_nonneg hD (hw0 L)) h
  have h5 : ∑ v ∈ range L, (k - a v) * w v
      = k * ∑ v ∈ range L, w v - ∑ v ∈ range L, a v * w v := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  linarith

/-- Level `j` ends a backward window whose mean dwell time is at least `k`. -/
def Rich (n : ℕ → ℕ) (k j : ℕ) : Prop :=
  ∃ H, H ≤ j ∧ k * (H+1) ≤ ∑ v ∈ range (H+1), n (j - v)

open Classical in
/-- Discrete rising-sun lemma, with constant one. -/
lemma rising_sun (n : ℕ → ℕ) (k T : ℕ) :
    k * ((range T).filter (Rich n k)).card ≤ ∑ i ∈ range T, n i := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    cases T with
    | zero => simp
    | succ t =>
      by_cases ht : Rich n k t
      · obtain ⟨H, hH, hsum⟩ := ht
        have hT : t + 1 = (t - H) + (H+1) := by omega
        have hih := ih (t - H) (by omega)
        have hs : ∑ i ∈ range (t+1), n i
            = ∑ i ∈ range (t-H), n i + ∑ v ∈ range (H+1), n (t - v) := by
          rw [hT, sum_range_add]
          congr 1
          rw [← sum_range_reflect (fun x => n (t - H + x)) (H+1)]
          refine sum_congr rfl fun v hv => ?_
          rw [mem_range] at hv
          congr 1; omega
        have hc : ((range (t+1)).filter (Rich n k)).card
            ≤ ((range (t-H)).filter (Rich n k)).card + (H+1) := by
          rw [hT, range_add, filter_union]
          refine le_trans (card_union_le _ _) (Nat.add_le_add_left ?_ _)
          refine le_trans (card_filter_le _ _) ?_
          simp
        rw [hs]
        calc k * ((range (t+1)).filter (Rich n k)).card
            ≤ k * (((range (t-H)).filter (Rich n k)).card + (H+1)) := Nat.mul_le_mul_left _ hc
          _ = k * ((range (t-H)).filter (Rich n k)).card + k * (H+1) := Nat.mul_add _ _ _
          _ ≤ _ := Nat.add_le_add hih hsum
      · have hih := ih t (by omega)
        rw [range_add_one, filter_insert, ite_eq_right ht, sum_insert notMem_range_self]
        omega

/-! ### Deterministic core, on an arbitrary sequence `L` of levels (`L i` = level at step `i`) -/

/-- Number of the first `N` steps spent at level `j`. -/
def cdwell (L : ℕ → ℕ) (N j : ℕ) : ℕ := ((range N).filter (fun i => L i = j)).card

/-- Information about type `m` collected at levels `≤ j`, with weight `w` per step. -/
def cinfo (w : ℤ → ℝ) (L : ℕ → ℕ) (N m j : ℕ) : ℝ :=
  ∑ i ∈ range N, if L i ≤ j then w ((L i : ℤ) - m) else 0

/-- Steps among the first `N` spent at a level `≤ b`. -/
def ctime (L : ℕ → ℕ) (N b : ℕ) : ℕ := ((range N).filter (fun i => L i < b + 1)).card

lemma ctime_le (L : ℕ → ℕ) (N b : ℕ) : ctime L N b ≤ N :=
  (card_filter_le _ _).trans (card_range N).le

/-- If level `s+m` has short dwell only when the information exceeds `c`, it ends a rich window. -/
lemma rich_of_info (w : ℤ → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hwm : Monotone w) (L : ℕ → ℕ)
    (N m s k : ℕ) (J c : ℝ) (hJ : ∀ n : ℕ, ∑ v ∈ range n, w ((s:ℤ) - v) ≤ J) (hkJ : (k:ℝ) * J ≤ c)
    (h : cdwell L N (s+m) < k → c < cinfo w L N m (s+m)) :
    Rich (cdwell L N) k (s+m) := by
  by_cases hd : cdwell L N (s+m) < k
  swap
  · exact ⟨0, Nat.zero_le _, by simpa using not_lt.1 hd⟩
  have hI := h hd
  by_contra hno
  apply not_le.2 hI
  set j := s + m with hj
  have h1 : cinfo w L N m j = ∑ x ∈ range (j+1), (cdwell L N x : ℝ) * w ((x:ℤ) - m) := by
    unfold cinfo cdwell
    rw [← sum_filter,
      ← sum_fiberwise_of_maps_to (t := range (j+1)) (g := fun i => L i)
        (fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2))]
    refine sum_congr rfl fun x hx => ?_
    have hx' : x ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hx)
    have e : ((range N).filter (fun i => L i ≤ j)).filter (fun i => L i = x)
        = (range N).filter (fun i => L i = x) := by
      rw [filter_filter]
      refine filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [e, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  have h2 : cinfo w L N m j = ∑ v ∈ range (j+1), (cdwell L N (j - v) : ℝ) * w ((s:ℤ) - v) := by
    rw [h1, ← sum_range_reflect (fun x => (cdwell L N x : ℝ) * w ((x:ℤ) - m)) (j+1)]
    refine sum_congr rfl fun v hv => ?_
    have hv' : v ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hv)
    have e1 : j + 1 - 1 - v = j - v := by omega
    have e2 : (((j - v : ℕ)) : ℤ) - m = (s:ℤ) - v := by omega
    rw [e1, e2]
  have hw : Antitone (fun v : ℕ => w ((s:ℤ) - v)) := fun a b hab => hwm (by omega)
  have h5 := window_bound (fun v => (cdwell L N (j - v) : ℝ))
    (fun v => w ((s:ℤ) - v)) k (j+1) hw (fun v => hw0 _) (by
      intro H hH
      cases H with
      | zero => simp
      | succ H =>
        have : ¬ k * (H+1) ≤ ∑ v ∈ range (H+1), cdwell L N (j - v) :=
          fun h => hno ⟨H, by omega, h⟩
        have := (not_le.1 this).le
        exact_mod_cast this)
  rw [h2]
  calc _ ≤ (k:ℝ) * ∑ v ∈ range (j+1), w ((s:ℤ) - v) := h5
    _ ≤ (k:ℝ) * J := mul_le_mul_of_nonneg_left (hJ _) (Nat.cast_nonneg _)
    _ ≤ c := hkJ

/-- **Pathwise bound.** For any set `T` of types `≤ M`:
`k |T| ≤ (steps at levels ≤ s+M) + k (number of bad types)`. -/
lemma path_bound (w : ℤ → ℝ) (hw0 : ∀ r, 0 ≤ w r) (hwm : Monotone w) (L : ℕ → ℕ)
    (N M s k : ℕ) (J c : ℝ) (hJ : ∀ n : ℕ, ∑ v ∈ range n, w ((s:ℤ) - v) ≤ J) (hkJ : (k:ℝ) * J ≤ c)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ M) (bad : ℕ → Prop) [DecidablePred bad]
    (hgood : ∀ m ∈ T, ¬ bad m → cdwell L N (s+m) < k → c < cinfo w L N m (s+m)) :
    k * T.card ≤ ctime L N (s+M) + k * (T.filter bad).card := by
  classical
  set n := cdwell L N with hn
  set G := T.filter (fun m => ¬ bad m) with hG
  have h1 : G.card ≤ ((range (s+M+1)).filter (Rich n k)).card := by
    refine card_le_card_of_injOn (fun m => s + m) (fun m hm => ?_)
      (fun a _ b _ h => Nat.add_left_cancel h)
    simp only [hG, coe_filter, mem_range, Set.mem_ofPred_eq] at hm ⊢
    have := hT m hm.1
    exact ⟨by omega, rich_of_info w hw0 hwm L N m s k J c hJ hkJ (hgood m hm.1 hm.2)⟩
  have h2 := rising_sun n k (s+M+1)
  have h3 : ∑ i ∈ range (s+M+1), n i = ctime L N (s+M) := by
    have h4 := card_eq_sum_card_fiberwise (f := L)
      (s := (range N).filter (fun i => L i < s+M+1)) (t := range (s+M+1))
      (fun i hi => mem_range.2 (mem_filter.1 hi).2)
    unfold ctime
    rw [h4]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_range] at hx
    simp only [hn, cdwell]
    rw [filter_filter]
    congr 1
    exact filter_congr fun i _ => ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have h6 := card_filter_add_card_filter_not (s := T) bad
  rw [← hG] at h6
  calc k * T.card = k * (T.filter bad).card + k * G.card := by
        rw [← Nat.mul_add]
        congr 1
        convert h6.symm
    _ ≤ k * (T.filter bad).card + ctime L N (s+M) :=
        Nat.add_le_add_left ((Nat.mul_le_mul_left _ h1).trans (h2.trans h3.le)) _
    _ = _ := Nat.add_comm _ _

/-! ### The counting (Bernoulli) model -/

section Model

variable {Ω : Type*} [Fintype Ω]
variable (μ : Ω → ℝ) (lev : Ω → List Bool → ℕ) (θ : ℤ → ℝ) (N : ℕ)

/-- Information (in nats) carried by one step at relative level `r`. -/
noncomputable def info1 (r : ℤ) : ℝ := - log (1 - θ r)

/-- Expectation of `f` over the remaining `n` observations, for type `m`, after history `l`.
This recursion IS the law of the observation path under type `m` and seed `ω`. -/
noncomputable def Ex (ω : Ω) (m : ℕ) : ℕ → List Bool → (List Bool → ℝ) → ℝ
  | 0, l, f => f l
  | n+1, l, f =>
      θ ((lev ω l : ℤ) - m) * Ex ω m n (l ++ [true]) f
        + (1 - θ ((lev ω l : ℤ) - m)) * Ex ω m n (l ++ [false]) f

/-- Expectation under type `m` of a function of (seed, observation path of length `N`). -/
noncomputable def Exp (m : ℕ) (F : Ω → List Bool → ℝ) : ℝ :=
  ∑ ω, μ ω * Ex lev θ ω m N [] (F ω)

open Classical in
/-- Probability of an event under type `m`. -/
noncomputable def Pr (m : ℕ) (A : Ω → List Bool → Prop) : ℝ :=
  Exp μ lev θ N m (fun ω o => if A ω o then 1 else 0)

/-- Number of steps spent at level `j`. -/
def dwell (ω : Ω) (j : ℕ) (o : List Bool) : ℕ := cdwell (fun i => lev ω (o.take i)) N j

/-- Level reached after `N` observations. -/
def final (ω : Ω) (o : List Bool) : ℕ := lev ω (o.take N)

/-- Type `m` is violated: a level below `m + S` was left too early. -/
def Violated (κ : ℤ → ℕ) (S m : ℕ) (ω : Ω) (o : List Bool) : Prop :=
  ∃ j, j < m + S ∧ j < final lev N ω o ∧ dwell lev N ω j o < κ ((j:ℤ) - m)

/-- Type-`m` information collected up to the moment level `j` is left. -/
noncomputable def infoUpTo (ω : Ω) (m j : ℕ) (o : List Bool) : ℝ :=
  cinfo (info1 θ) (fun i => lev ω (o.take i)) N m j

/-! ### Basic properties of the path law -/

lemma Ex_const (ω : Ω) (m n : ℕ) (l : List Bool) (f : List Bool → ℝ) (a : ℝ)
    (h : ∀ t : List Bool, t.length = n → f (l ++ t) = a) : Ex lev θ ω m n l f = a := by
  induction n generalizing l with
  | zero => simpa [Ex] using h [] rfl
  | succ n ih =>
    have h1 : ∀ b : Bool, Ex lev θ ω m n (l ++ [b]) f = a := fun b =>
      ih (l ++ [b]) (fun t ht => by simpa using h (b :: t) (by simp [ht]))
    simp only [Ex, h1]; ring

variable (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1)
include hθ0 hθ1

lemma Ex_mono (ω : Ω) (m n : ℕ) (l : List Bool) (f g : List Bool → ℝ)
    (h : ∀ t : List Bool, t.length = n → f (l ++ t) ≤ g (l ++ t)) :
    Ex lev θ ω m n l f ≤ Ex lev θ ω m n l g := by
  induction n generalizing l with
  | zero => simpa [Ex] using h [] rfl
  | succ n ih =>
    have h1 : ∀ b : Bool, Ex lev θ ω m n (l ++ [b]) f ≤ Ex lev θ ω m n (l ++ [b]) g := fun b =>
      ih (l ++ [b]) (fun t ht => by simpa using h (b :: t) (by simp [ht]))
    simp only [Ex]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 true) (hθ0 _))
      (mul_le_mul_of_nonneg_left (h1 false) (by linarith [hθ1 ((lev ω l : ℤ) - m)]))

omit hθ0 hθ1 in
lemma Ex_add (ω : Ω) (m n : ℕ) (l : List Bool) (f g : List Bool → ℝ) :
    Ex lev θ ω m n l (fun o => f o + g o) = Ex lev θ ω m n l f + Ex lev θ ω m n l g := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [Ex, ih]; ring

omit hθ0 hθ1 in
lemma Ex_mul (ω : Ω) (m n : ℕ) (l : List Bool) (a : ℝ) (f : List Bool → ℝ) :
    Ex lev θ ω m n l (fun o => a * f o) = a * Ex lev θ ω m n l f := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp only [Ex, ih]; ring

lemma info1_nonneg (r : ℤ) : 0 ≤ info1 θ r := by
  have h := log_nonpos (x := 1 - θ r) (by linarith [hθ1 r]) (by linarith [hθ0 r])
  unfold info1; linarith

lemma exp_neg_info1 (r : ℤ) : exp (- info1 θ r) = 1 - θ r := by
  unfold info1; rw [neg_neg, exp_log (by linarith [hθ1 r])]

omit hθ0 in
lemma info1_mono (hθm : Monotone θ) : Monotone (info1 θ) := fun a b hab => by
  have h4 := log_le_log (by linarith [hθ1 b]) (show 1 - θ b ≤ 1 - θ a by linarith [hθm hab])
  simp only [info1]; linarith

/-! ### Change of measure, proved on the path space -/

variable (hθm : Monotone θ) (hlev : ∀ ω l t, lev ω l ≤ lev ω (l ++ t))
include hθm hlev

/-- If an event is settled once level `j` is left, and on it the type-`m` information is at most
`B`, then its probability under a heavier type `M` is at most `e^B` times that under `m`. -/
lemma change_of_measure_path (ω : Ω) (m M j : ℕ) (hmM : m ≤ M) (A : List Bool → Prop)
    [DecidablePred A] (n : ℕ) (l : List Bool) (B : ℝ) (hB : 0 ≤ B) (hn : l.length + n = N)
    (hdec : ∀ l' t t' : List Bool, l <+: l' → j < lev ω l' → l'.length + t.length = N →
      l'.length + t'.length = N → (A (l' ++ t) ↔ A (l' ++ t')))
    (hinfo : ∀ t : List Bool, t.length = n → A (l ++ t) →
      (∑ i ∈ Ico l.length N, if lev ω ((l ++ t).take i) ≤ j
        then info1 θ ((lev ω ((l ++ t).take i) : ℤ) - m) else 0) ≤ B) :
    Ex lev θ ω M n l (fun o => if A o then 1 else 0)
      ≤ exp B * Ex lev θ ω m n l (fun o => if A o then 1 else 0) := by
  induction n generalizing l B with
  | zero =>
    simp only [Ex]
    refine le_mul_of_one_le_left ?_ (one_le_exp hB)
    split_ifs <;> norm_num
  | succ n ih =>
    have hnonneg : ∀ (m' n' : ℕ) (l' : List Bool),
        0 ≤ Ex lev θ ω m' n' l' (fun o => if A o then 1 else 0) := by
      intro m' n' l'
      have := Ex_mono lev θ hθ0 hθ1 ω m' n' l' (fun _ => 0) (fun o => if A o then 1 else 0)
        (fun t _ => by split_ifs <;> norm_num)
      rwa [Ex_const lev θ ω m' n' l' _ 0 (fun _ _ => rfl)] at this
    by_cases hj : j < lev ω l
    · -- the event is already settled
      have hrep : (List.replicate (n+1) true).length = n+1 := List.length_replicate
      have hc : ∀ t : List Bool, t.length = n+1 → (if A (l ++ t) then (1:ℝ) else 0)
          = if A (l ++ List.replicate (n+1) true) then 1 else 0 := by
        intro t ht
        have := hdec l t (List.replicate (n+1) true) (List.prefix_refl l) hj (by omega) (by omega)
        simp only [this]
      rw [Ex_const lev θ ω M (n+1) l _ _ hc, Ex_const lev θ ω m (n+1) l _ _ hc]
      refine le_mul_of_one_le_left ?_ (one_le_exp hB)
      split_ifs <;> norm_num
    · rw [not_lt] at hj
      set r : ℤ := (lev ω l : ℤ) - m with hr
      set h := info1 θ r with hh
      have branch : ∀ b : Bool,
          Ex lev θ ω M n (l ++ [b]) (fun o => if A o then 1 else 0)
            ≤ exp (B - h) * Ex lev θ ω m n (l ++ [b]) (fun o => if A o then 1 else 0) := by
        intro b
        by_cases hex : ∃ t : List Bool, t.length = n ∧ A (l ++ [b] ++ t)
        swap
        · have h0 : ∀ t : List Bool, t.length = n →
              (if A (l ++ [b] ++ t) then (1:ℝ) else 0) = 0 :=
            fun t ht => ite_eq_right (fun hA => hex ⟨t, ht, hA⟩)
          rw [Ex_const lev θ ω M n _ _ 0 h0]
          exact mul_nonneg (exp_pos _).le (hnonneg _ _ _)
        have hstep : ∀ t : List Bool, t.length = n → A (l ++ [b] ++ t) →
            h + (∑ i ∈ Ico (l ++ [b]).length N, if lev ω ((l ++ [b] ++ t).take i) ≤ j
              then info1 θ ((lev ω ((l ++ [b] ++ t).take i) : ℤ) - m) else 0) ≤ B := by
          intro t ht hA
          have e : l ++ [b] ++ t = l ++ (b :: t) := by simp
          have h1 := hinfo (b :: t) (by simp [ht]) (e ▸ hA)
          rw [← e] at h1
          have hlt : l.length < N := by omega
          have htake : (l ++ [b] ++ t).take l.length = l := by
            rw [e]; exact List.take_left
          rw [sum_eq_sum_Ico_succ_bot hlt, htake, ite_eq_left hj] at h1
          simpa [hh, hr] using h1
        have hBh : 0 ≤ B - h := by
          obtain ⟨t, ht, hA⟩ := hex
          have h1 := hstep t ht hA
          have h2 : 0 ≤ ∑ i ∈ Ico (l ++ [b]).length N, if lev ω ((l ++ [b] ++ t).take i) ≤ j
              then info1 θ ((lev ω ((l ++ [b] ++ t).take i) : ℤ) - m) else 0 :=
            sum_nonneg fun i _ => by
              split_ifs
              exacts [info1_nonneg θ hθ0 hθ1 _, le_rfl]
          linarith
        refine ih (l ++ [b]) (B - h) hBh (by simp; omega) ?_ ?_
        · intro l' t t' hp
          exact hdec l' t t' ((List.prefix_append l [b]).trans hp)
        · intro t ht hA
          linarith [hstep t ht hA]
      have hle : θ ((lev ω l : ℤ) - M) ≤ θ r := hθm (by omega)
      have he : exp (B - h) = exp B * (1 - θ r) := by
        rw [sub_eq_add_neg, exp_add, hh, exp_neg_info1 θ hθ0 hθ1]
      have hθr1 : 0 ≤ 1 - θ r := by linarith [hθ1 r]
      set X1 := Ex lev θ ω m n (l ++ [true]) (fun o => if A o then 1 else 0) with hX1
      set X0 := Ex lev θ ω m n (l ++ [false]) (fun o => if A o then 1 else 0) with hX0
      have hX1n : 0 ≤ X1 := hnonneg _ _ _
      have hX0n : 0 ≤ X0 := hnonneg _ _ _
      have hM0 : 0 ≤ θ ((lev ω l : ℤ) - M) := hθ0 _
      have hM1 : 0 ≤ 1 - θ ((lev ω l : ℤ) - M) := by linarith [hθ1 ((lev ω l : ℤ) - M)]
      have c1 : θ ((lev ω l : ℤ) - M) * (1 - θ r) ≤ θ r := by
        have : θ ((lev ω l : ℤ) - M) * (1 - θ r) ≤ θ ((lev ω l : ℤ) - M) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [hθ0 r]) hM0
        linarith
      have c0 : (1 - θ ((lev ω l : ℤ) - M)) * (1 - θ r) ≤ 1 - θ r :=
        mul_le_of_le_one_left hθr1 (by linarith [hθ0 ((lev ω l : ℤ) - M)])
      have b1 := mul_le_mul_of_nonneg_left (branch true) hM0
      have b0 := mul_le_mul_of_nonneg_left (branch false) hM1
      rw [he, ← hX1] at b1
      rw [he, ← hX0] at b0
      have d1 := mul_le_mul_of_nonneg_left c1 (mul_nonneg (exp_pos B).le hX1n)
      have d0 := mul_le_mul_of_nonneg_left c0 (mul_nonneg (exp_pos B).le hX0n)
      simp only [Ex]
      rw [← hr, ← hX1, ← hX0]
      calc _ ≤ θ ((lev ω l : ℤ) - M) * (exp B * (1 - θ r) * X1)
              + (1 - θ ((lev ω l : ℤ) - M)) * (exp B * (1 - θ r) * X0) := add_le_add b1 b0
        _ = exp B * X1 * (θ ((lev ω l : ℤ) - M) * (1 - θ r))
              + exp B * X0 * ((1 - θ ((lev ω l : ℤ) - M)) * (1 - θ r)) := by ring
        _ ≤ exp B * X1 * θ r + exp B * X0 * (1 - θ r) := add_le_add d1 d0
        _ = exp B * (θ r * X1 + (1 - θ r) * X0) := by ring

/-- The event "level `j` is left after fewer than `k` steps, with type-`m` information `≤ c`". -/
def Bad (m j k : ℕ) (c : ℝ) (ω : Ω) (o : List Bool) : Prop :=
  j < final lev N ω o ∧ dwell lev N ω j o < k ∧ infoUpTo lev θ N ω m j o ≤ c

open Classical in
/-- **Change of measure** (nothing assumed about likelihoods): `P_M(Bad) ≤ e^c P_m(Bad)`. -/
theorem change_of_measure (hμ : ∀ ω, 0 ≤ μ ω) (m M j k : ℕ) (hmM : m ≤ M) (c : ℝ) (hc : 0 ≤ c) :
    Pr μ lev θ N M (Bad lev θ N m j k c) ≤ exp c * Pr μ lev θ N m (Bad lev θ N m j k c) := by
  unfold Pr Exp
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
  refine change_of_measure_path lev θ N hθ0 hθ1 hθm hlev ω m M j hmM _ N [] c hc (by simp) ?_ ?_
  · intro l' t t' _ hj h1 h2
    have key : ∀ t : List Bool, l'.length + t.length = N →
        (Bad lev θ N m j k c ω (l' ++ t) ↔
          ((((range l'.length).filter (fun i => lev ω (l'.take i) = j)).card < k) ∧
          (∑ i ∈ range l'.length, if lev ω (l'.take i) ≤ j
            then info1 θ ((lev ω (l'.take i) : ℤ) - m) else 0) ≤ c)) := by
      intro t ht
      have hlate : ∀ i, l'.length ≤ i → j < lev ω ((l' ++ t).take i) := by
        intro i hi
        have e : (l' ++ t).take i = l' ++ t.take (i - l'.length) := by
          rw [List.take_append, List.take_of_length_le hi]
        rw [e]; exact lt_of_lt_of_le hj (hlev ω l' _)
      have hearly : ∀ i, i < l'.length → (l' ++ t).take i = l'.take i := fun i hi =>
        List.take_append_of_le_length hi.le
      have hfin : j < final lev N ω (l' ++ t) := hlate N (by omega)
      have hd : dwell lev N ω j (l' ++ t)
          = ((range l'.length).filter (fun i => lev ω (l'.take i) = j)).card := by
        unfold dwell cdwell
        congr 1
        ext i
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨_, h3⟩
          have : i < l'.length := by
            by_contra hcon
            have := hlate i (by omega)
            omega
          exact ⟨this, by rwa [hearly i this] at h3⟩
        · rintro ⟨h3, h4⟩
          exact ⟨by omega, by rwa [hearly i h3]⟩
      have hI : infoUpTo lev θ N ω m j (l' ++ t)
          = ∑ i ∈ range l'.length, if lev ω (l'.take i) ≤ j
              then info1 θ ((lev ω (l'.take i) : ℤ) - m) else 0 := by
        unfold infoUpTo cinfo
        rw [← sum_subset (range_mono (show l'.length ≤ N by omega))]
        · exact sum_congr rfl fun i hi => by simp only [hearly i (mem_range.1 hi)]
        · intro i _ hi
          rw [mem_range, not_lt] at hi
          exact ite_eq_right (not_le.2 (hlate i hi))
      unfold Bad
      rw [hd, hI]
      exact and_iff_right hfin
    rw [key t h1, key t' h2]
  · intro t _ hA
    simpa [infoUpTo, cinfo, ← range_eq_Ico] using hA.2.2

/-! ### The lower bound -/

open Classical in
/-- **Expected number of bad types** under the heaviest type: at most `|T| p e^c`. -/
theorem expected_bad (hμ : ∀ ω, 0 ≤ μ ω) (κ : ℤ → ℕ) (S M s : ℕ) (hs : s < S) (p c : ℝ)
    (hc : 0 ≤ c) (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ M)
    (safe : ∀ m ∈ T, Pr μ lev θ N m (Violated lev N κ S m) ≤ p) :
    ∑ m ∈ T, Pr μ lev θ N M (Bad lev θ N m (s+m) (κ s) c) ≤ T.card * (exp c * p) := by
  have h : ∀ m ∈ T, Pr μ lev θ N M (Bad lev θ N m (s+m) (κ s) c) ≤ exp c * p := by
    intro m hm
    refine (change_of_measure μ lev θ N hθ0 hθ1 hθm hlev hμ m M (s+m) (κ s) (hT m hm) c hc).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ (safe m hm)) (exp_pos _).le)
    unfold Pr Exp
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
    refine Ex_mono lev θ hθ0 hθ1 ω m N [] _ _ fun t _ => ?_
    dsimp only
    by_cases hB : Bad lev θ N m (s+m) (κ s) c ω ([] ++ t)
    · have hV : Violated lev N κ S m ω ([] ++ t) := by
        refine ⟨s+m, by omega, hB.1, ?_⟩
        have e : (((s+m : ℕ)) : ℤ) - m = s := by omega
        rw [e]; exact hB.2.1
      rw [ite_eq_left hB, ite_eq_left hV]
    · rw [ite_eq_right hB]; split_ifs <;> norm_num
  refine (sum_le_sum h).trans ?_
  simp

omit hθm hlev in
open Classical in
/-- Linearity: the expected number of bad types is the sum of their probabilities. -/
lemma Ex_count (ω : Ω) (M : ℕ) (T : Finset ℕ) (A : ℕ → List Bool → Prop) :
    Ex lev θ ω M N [] (fun o => ((T.filter (fun m => A m o)).card : ℝ))
      = ∑ m ∈ T, Ex lev θ ω M N [] (fun o => if A m o then 1 else 0) := by
  simp only [← sum_boole]
  induction T using Finset.induction_on with
  | empty => simpa using Ex_const lev θ ω M N [] (fun _ => (0:ℝ)) 0 (fun _ _ => rfl)
  | insert a t ha ih =>
    simp only [sum_insert ha]
    rw [Ex_add lev θ, ih]

omit hθm hlev in
lemma p_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (κ : ℤ → ℕ) (S m : ℕ) (p : ℝ)
    (safe : Pr μ lev θ N m (Violated lev N κ S m) ≤ p) : 0 ≤ p := by
  classical
  refine le_trans ?_ safe
  unfold Pr Exp
  refine sum_nonneg fun ω _ => mul_nonneg (hμ ω) ?_
  have := Ex_mono lev θ hθ0 hθ1 ω m N [] (fun _ => 0)
    (fun o => if Violated lev N κ S m ω o then 1 else 0) (fun t _ => by split_ifs <;> norm_num)
  rwa [Ex_const lev θ ω m N [] _ 0 (fun _ _ => rfl)] at this

/-- **Discrete lower bound (counting sensor).**  Let `T` be any set of types `≤ M`.  Suppose every
type in `T` is violated with probability at most `p`, and type `M` is finished within `N` steps with
probability at least `1 - q`.  Let `s < S`, `J` an upper bound for the information sums up to
relative level `s`, and `κ s * J ≤ c`.  Then `κ s |T| (1 - p e^c/(1-q)) ≤ N`. -/
theorem lower_bound (hμ : ∀ ω, 0 ≤ μ ω) (κ : ℤ → ℕ) (S M s : ℕ) (hs : s < S)
    (J c p q : ℝ) (hc : 0 ≤ c) (hq : q < 1)
    (hJ : ∀ n : ℕ, ∑ v ∈ range n, info1 θ ((s:ℤ) - v) ≤ J) (hkJ : (κ s : ℝ) * J ≤ c)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ M)
    (safe : ∀ m ∈ T, Pr μ lev θ N m (Violated lev N κ S m) ≤ p)
    (done : 1 - q ≤ Pr μ lev θ N M (fun ω o => M + S ≤ final lev N ω o)) :
    (κ s : ℝ) * T.card * (1 - p * exp c / (1-q)) ≤ N := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨m0, hm0⟩
  · simp
  set k := κ s with hk
  have hbad := expected_bad μ lev θ N hθ0 hθ1 hθm hlev hμ κ S M s hs p c hc T hT safe
  rw [← hk] at hbad
  have hp : 0 ≤ p := p_nonneg μ lev θ N hθ0 hθ1 hμ κ S m0 p (safe m0 hm0)
  have hq' : 0 < 1 - q := by linarith
  have hbound : 0 ≤ (k:ℝ) * (T.card * (exp c * p)) := by positivity
  set D : ℝ := (k:ℝ) * T.card - N with hD
  have main : D * (1-q) ≤ (k:ℝ) * (T.card * (exp c * p)) := by
    rcases le_or_gt D 0 with h | h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h hq'.le) hbound
    have step : D * Pr μ lev θ N M (fun ω o => M + S ≤ final lev N ω o)
        ≤ (k:ℝ) * ∑ m ∈ T, Pr μ lev θ N M (Bad lev θ N m (s+m) k c) := by
      unfold Pr Exp
      rw [sum_comm, mul_sum, mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rw [← mul_sum, mul_left_comm D, mul_left_comm (k:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
      rw [← Ex_count lev θ N hθ0 hθ1 ω M T (fun m o => Bad lev θ N m (s+m) k c ω o),
        ← Ex_mul lev θ, ← Ex_mul lev θ]
      refine Ex_mono lev θ hθ0 hθ1 ω M N [] _ _ fun t _ => ?_
      dsimp only
      rw [List.nil_append]
      by_cases hf : M + S ≤ final lev N ω t
      swap
      · rw [ite_eq_right hf, mul_zero]; positivity
      have h1 := path_bound (info1 θ) (info1_nonneg θ hθ0 hθ1) (info1_mono θ hθ1 hθm)
        (fun i => lev ω (t.take i)) N M s k J c hJ hkJ T hT
        (fun m => Bad lev θ N m (s+m) k c ω t) (fun m hm hnb hd => by
          by_contra hcon
          have := hT m hm
          exact hnb ⟨show s+m < final lev N ω t by omega, hd, not_lt.1 hcon⟩)
      have h2 : (k:ℝ) * T.card ≤ N + k *
          ((T.filter (fun m => Bad lev θ N m (s+m) k c ω t)).card : ℝ) := by
        exact_mod_cast h1.trans (Nat.add_le_add_right (ctime_le _ _ _) _)
      rw [ite_eq_left hf, mul_one]
      linarith
    calc D * (1-q) ≤ D * Pr μ lev θ N M (fun ω o => M + S ≤ final lev N ω o) :=
          mul_le_mul_of_nonneg_left done h.le
      _ ≤ _ := step
      _ ≤ _ := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)
  have h3 : D ≤ (k:ℝ) * (T.card * (exp c * p)) / (1-q) := (le_div_iff₀ hq').2 main
  have h4 : (k:ℝ) * T.card * (1 - p * exp c / (1-q))
      = (k:ℝ) * T.card - (k:ℝ) * (T.card * (exp c * p)) / (1-q) := by ring
  rw [h4]; linarith

/-- **Mean completion time**: if every path of length `N` finishes type `M`, the expected number of steps spent at
levels `≤ s+M` under type `M` is at least `κ s * |T| * (1 - p e^c)`. -/
theorem mean_time_bound (hμ : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (κ : ℤ → ℕ) (S M s : ℕ)
    (hs : s < S) (J c p : ℝ) (hc : 0 ≤ c)
    (hJ : ∀ n : ℕ, ∑ v ∈ range n, info1 θ ((s:ℤ) - v) ≤ J) (hkJ : (κ s : ℝ) * J ≤ c)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ M)
    (safe : ∀ m ∈ T, Pr μ lev θ N m (Violated lev N κ S m) ≤ p)
    (finishes : ∀ ω o, o.length = N → M + S ≤ final lev N ω o) :
    (κ s : ℝ) * T.card * (1 - p * exp c)
      ≤ Exp μ lev θ N M (fun ω o => (ctime (fun i => lev ω (o.take i)) N (s+M) : ℝ)) := by
  classical
  have hbad := expected_bad μ lev θ N hθ0 hθ1 hθm hlev hμ κ S M s hs p c hc T hT safe
  set k := κ s with hk
  have h : (k:ℝ) * T.card ≤ Exp μ lev θ N M (fun ω o => (ctime (fun i => lev ω (o.take i)) N (s+M) : ℝ))
      + k * ∑ m ∈ T, Pr μ lev θ N M (Bad lev θ N m (s+m) k c) := by
    have e : (k:ℝ) * T.card = ∑ ω, μ ω * ((k:ℝ) * T.card) := by rw [← sum_mul, hμ1, one_mul]
    unfold Pr Exp
    rw [e, sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum, mul_left_comm (k:ℝ), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
    rw [← Ex_count lev θ N hθ0 hθ1 ω M T (fun m o => Bad lev θ N m (s+m) k c ω o),
      ← Ex_mul lev θ, ← Ex_add lev θ]
    refine le_trans (Ex_const lev θ ω M N [] (fun _ => (k:ℝ) * T.card) _ (fun _ _ => rfl)).ge
      (Ex_mono lev θ hθ0 hθ1 ω M N [] _ _ fun t ht => ?_)
    dsimp only
    rw [List.nil_append]
    have h1 := path_bound (info1 θ) (info1_nonneg θ hθ0 hθ1) (info1_mono θ hθ1 hθm)
      (fun i => lev ω (t.take i)) N M s k J c hJ hkJ T hT
      (fun m => Bad lev θ N m (s+m) k c ω t) (fun m hm hnb hd => by
        by_contra hcon
        have := hT m hm
        have := finishes ω t ht
        exact hnb ⟨show s+m < final lev N ω t by omega, hd, not_lt.1 hcon⟩)
    exact_mod_cast h1
  have hb := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℝ) k)
  have e : (k:ℝ) * T.card * (1 - p * exp c) = (k:ℝ) * T.card - k * (T.card * (exp c * p)) := by ring
  rw [e]; linarith

end Model

/-! ### Non-vacuity: the hypotheses are satisfiable (no sensor, fixed pace of `k` steps a level). -/

example (k S M : ℕ) (hk : 0 < k) :
    let lev : Unit → List Bool → ℕ := fun _ l => l.length / k
    (∀ (ω : Unit) l t, lev ω l ≤ lev ω (l ++ t)) ∧
    (∀ m ≤ M, Pr (fun _ => 1) lev (fun _ => 0) (k*(M+S)) m
        (Violated lev (k*(M+S)) (fun _ => k) S m) ≤ 0) ∧
    1 - 0 ≤ Pr (fun _ => 1) lev (fun _ => 0) (k*(M+S)) M
        (fun ω o => M + S ≤ final lev (k*(M+S)) ω o) := by
  intro lev
  have h0 : ∀ r : ℤ, (0:ℝ) ≤ (fun _ : ℤ => (0:ℝ)) r := fun _ => le_rfl
  have h1 : ∀ r : ℤ, (fun _ : ℤ => (0:ℝ)) r < 1 := fun _ => one_pos
  have hlen : ∀ (m n : ℕ) (l : List Bool) (A : List Bool → Prop) [DecidablePred A] (a : ℝ),
      (∀ t : List Bool, t.length = n → (if A (l ++ t) then (1:ℝ) else 0) = a) →
      Ex lev (fun _ => 0) () m n l (fun o => if A o then 1 else 0) = a :=
    fun m n l A _ a h => Ex_const lev _ () m n l _ a h
  have htake : ∀ (o : List Bool) i, o.length = k*(M+S) → i ≤ k*(M+S) → (o.take i).length = i :=
    fun o i ho hi => by rw [List.length_take]; omega
  have hfin : ∀ o : List Bool, o.length = k*(M+S) → final lev (k*(M+S)) () o = M+S := by
    intro o ho
    simp only [final, lev, htake o _ ho le_rfl]
    exact Nat.mul_div_cancel_left _ hk
  refine ⟨fun _ l t => Nat.div_le_div_right (by simp), fun m hm => ?_, ?_⟩
  · classical
    unfold Pr Exp
    rw [Fintype.sum_unique, one_mul]
    refine (hlen m _ [] (Violated lev (k*(M+S)) (fun _ => k) S m ()) 0 fun t ht => ?_).le
    rw [List.nil_append, ite_eq_right]
    rintro ⟨j, _, hj, hd⟩
    rw [hfin t ht] at hj
    have hdw : k ≤ dwell lev (k*(M+S)) () j t := by
      unfold dwell
      have hsub : Finset.Ico (k*j) (k*j+k) ⊆
          (range (k*(M+S))).filter (fun i => lev () (t.take i) = j) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have h2 : k*j+k ≤ k*(M+S) := by
          have : k*(j+1) ≤ k*(M+S) := Nat.mul_le_mul_left _ hj
          rwa [Nat.mul_add, Nat.mul_one] at this
        rw [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        simp only [lev, htake t i ht (by omega)]
        exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hi.1)
          (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact hi.2)
      have := card_le_card hsub
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact absurd (lt_of_lt_of_le hd hdw) (lt_irrefl _)
  · classical
    rw [sub_zero]
    unfold Pr Exp
    rw [Fintype.sum_unique, one_mul]
    refine (Ex_const lev _ _ _ _ _ _ 1 fun t ht => ?_).ge
    rw [List.nil_append]
    exact ite_eq_left (show M + S ≤ final lev (k*(M+S)) () t by rw [hfin t ht])

/-! ### The Gaussian model (real-valued observations, adaptive controller)

Step `i` produces `Y_i ~ N(-H(level_i - m), v)`.  The observation path is `x : ℕ → ℝ`; the level at
step `i` is `lev ω i x`, depending only on `x 0, …, x (i-1)` (causality), measurable, and
nondecreasing in `i`.  The law is the iterated integral `Ex`.  -/

lemma one_le_ofReal_aux {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp (a * B)) := by
  rw [ENNReal.one_le_ofReal]; exact one_le_exp (mul_nonneg ha hB)

open Classical in
/-- Indicator. -/
noncomputable def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0

lemma measurable_ind (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    Measurable (fun x => ind (x ∈ A)) := by
  classical
  exact Measurable.ite hA measurable_const measurable_const

section Gauss

variable {Ω : Type*} [Fintype Ω]
variable (lev : Ω → ℕ → (ℕ → ℝ) → ℕ) (H : ℤ → ℝ) (v : ℝ≥0) (N : ℕ)

/-- Information of one step at relative level `r`. -/
noncomputable def ginfo (r : ℤ) : ℝ := H r ^ 2 / (2 * v)

/-- Law of the remaining `n` observations for type `m`, after `k` observations stored in `x`. -/
noncomputable def GEx (ω : Ω) (m : ℕ) : ℕ → ℕ → (ℕ → ℝ) → ((ℕ → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, x, f => f x
  | n+1, k, x, f =>
      ∫⁻ y, GEx ω m n (k+1) (Function.update x k y) f
        ∂(gaussianReal (-H ((lev ω k x : ℤ) - m)) v)

/-- Probability for type `m`; `μ` is the law of the random seed. -/
noncomputable def GPr (μ : Ω → ℝ≥0∞) (m : ℕ) (f : Ω → (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ ω, μ ω * GEx lev H v ω m N 0 0 (f ω)

/-- One Gaussian step: the Hölder form of the change of measure. -/
lemma gauss_step (hv : v ≠ 0) (a b α : ℝ) (hα : 1 < α) (Y : ℝ → ℝ≥0∞) (hY : Measurable Y) :
    ∫⁻ y, (Y y) ^ ((α-1)/α) ∂(gaussianReal b v)
      ≤ ENNReal.ofReal (exp ((α-1) * ((b-a)^2 / (2*v))))
        * (∫⁻ y, Y y ∂(gaussianReal a v)) ^ ((α-1)/α) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hvr : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set ρ : ℝ → ℝ≥0∞ := fun y => gaussianPDF b v y / gaussianPDF a v y with hρ
  have hρm : Measurable ρ := (measurable_gaussianPDF b v).div (measurable_gaussianPDF a v)
  have hcancel : ∀ y, gaussianPDF a v y * ρ y = gaussianPDF b v y := fun y =>
    ENNReal.mul_div_cancel (gaussianPDF_pos a hv y).ne' gaussianPDF_lt_top.ne
  have hwd : ∀ (c : ℝ) (F : ℝ → ℝ≥0∞), Measurable F →
      ∫⁻ y, F y ∂(gaussianReal c v) = ∫⁻ y, gaussianPDF c v y * F y := by
    intro c F hF
    rw [gaussianReal_of_var_ne_zero c hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF c v) hF]
    rfl
  have h1 : ∫⁻ y, (Y y) ^ ((α-1)/α) ∂(gaussianReal b v)
      = ∫⁻ y, (ρ * fun y => (Y y) ^ ((α-1)/α)) y ∂(gaussianReal a v) := by
    rw [hwd b _ (hY.pow_const _), hwd a (ρ * fun y => (Y y) ^ ((α-1)/α))
      (hρm.mul (hY.pow_const _))]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, ← mul_assoc, hcancel]
  have hpq : α.HolderConjugate (α/(α-1)) := Real.HolderConjugate.conjExponent hα
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (gaussianReal a v) hpq hρm.aemeasurable
    (hY.pow_const ((α-1)/α)).aemeasurable
  have h3 : ∫⁻ y, (Y y ^ ((α-1)/α)) ^ (α/(α-1)) ∂(gaussianReal a v)
      = ∫⁻ y, Y y ∂(gaussianReal a v) := by
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.rpow_mul]
    have : (α-1)/α * (α/(α-1)) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  have h4 : ∫⁻ y, ρ y ^ α ∂(gaussianReal a v)
      = ENNReal.ofReal (exp (α * (α-1) * ((b-a)^2 / (2*v)))) := by
    have key : ∀ y, gaussianPDF a v y * ρ y ^ α
        = ENNReal.ofReal (exp (α * (α-1) * ((b-a)^2 / (2*v))))
          * gaussianPDF (a + α*(b-a)) v y := by
      intro y
      have hC : (0:ℝ) < (√(2 * π * v))⁻¹ := by positivity
      have hr : ρ y = ENNReal.ofReal
          (exp (-(y-b)^2/(2*v) - -(y-a)^2/(2*v))) := by
        rw [hρ]
        simp only [gaussianPDF]
        rw [← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos a v y hv)]
        congr 1
        rw [gaussianPDFReal, gaussianPDFReal, exp_sub, mul_div_mul_left _ _ hC.ne']
      rw [hr, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
      simp only [gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← ENNReal.ofReal_mul (exp_pos _).le]
      congr 1
      rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
      congr 2
      field_simp
      ring
    rw [hwd a (fun y => ρ y ^ α) (hρm.pow_const _), lintegral_congr key,
      lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv,
      mul_one]
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  rw [h3, h4, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
  have e1 : α * (α-1) * ((b-a)^2 / (2*v)) * (1/α) = (α-1) * ((b-a)^2 / (2*v)) := by
    field_simp
  have e2 : 1 / (α/(α-1)) = (α-1)/α := one_div_div _ _
  rw [e1, e2]

variable (hv : v ≠ 0)
variable (hlm : ∀ ω i, Measurable (lev ω i))
include hv

lemma GEx_const (ω : Ω) (m n k : ℕ) (x : ℕ → ℝ) (f : (ℕ → ℝ) → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → f x' = a) : GEx lev H v ω m n k x f = a := by
  induction n generalizing k x with
  | zero => exact h x (fun _ _ => rfl)
  | succ n ih =>
    have h1 : ∀ y, GEx lev H v ω m n (k+1) (Function.update x k y) f = a := fun y =>
      ih (k+1) _ (fun x' hx' => h x' (fun i hi => by
        rw [hx' i (by omega), Function.update_of_ne (by omega)]))
    simp only [GEx, h1, lintegral_const, measure_univ, mul_one]

omit hv in
include hlm in
lemma GEx_meas (ω : Ω) (m n k : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) (hv : v ≠ 0) :
    Measurable (fun x => GEx lev H v ω m n k x f) := by
  induction n generalizing k with
  | zero => exact hf
  | succ n ih =>
    have hmean : Measurable (fun x => -H ((lev ω k x : ℤ) - m)) :=
      (Measurable.of_discrete (f := fun l : ℕ => -H ((l:ℤ) - m))).comp (hlm ω k)
    have hu : Measurable (fun p : (ℕ → ℝ) × ℝ => Function.update p.1 k p.2) := by
      refine measurable_pi_iff.2 (fun i => ?_)
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
    have hF : Measurable (fun p : (ℕ → ℝ) × ℝ =>
        GEx lev H v ω m n (k+1) (Function.update p.1 k p.2) f) :=
      Measurable.comp (g := fun z : ℕ → ℝ => GEx lev H v ω m n (k+1) z f) (ih (k+1)) hu
    have hm1 : Measurable (fun p : (ℕ → ℝ) × ℝ => -H ((lev ω k p.1 : ℤ) - m)) :=
      Measurable.comp (g := fun z : ℕ → ℝ => -H ((lev ω k z : ℤ) - m)) hmean measurable_fst
    have h3 : Measurable (fun p : (ℕ → ℝ) × ℝ => gaussianPDF (-H ((lev ω k p.1 : ℤ) - m)) v p.2) := by
      unfold gaussianPDF gaussianPDFReal
      fun_prop
    have hG : Measurable (fun p : (ℕ → ℝ) × ℝ => gaussianPDF (-H ((lev ω k p.1 : ℤ) - m)) v p.2
        * GEx lev H v ω m n (k+1) (Function.update p.1 k p.2) f) := h3.mul hF
    have e : (fun x => GEx lev H v ω m (n+1) k x f) = fun x =>
        ∫⁻ y, gaussianPDF (-H ((lev ω k x : ℤ) - m)) v y
          * GEx lev H v ω m n (k+1) (Function.update x k y) f := by
      funext x
      have h4 : Measurable (fun y => GEx lev H v ω m n (k+1) (Function.update x k y) f) :=
        (ih (k+1)).comp (measurable_update x)
      show (∫⁻ y, GEx lev H v ω m n (k+1) (Function.update x k y) f
        ∂(gaussianReal (-H ((lev ω k x : ℤ) - m)) v)) = _
      rw [gaussianReal_of_var_ne_zero _ hv]
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ v) h4
    rw [e]
    exact hG.lintegral_prod_right'

omit hv in
lemma GEx_mono (ω : Ω) (m n k : ℕ) (x : ℕ → ℝ) (f g : (ℕ → ℝ) → ℝ≥0∞) (h : ∀ x', f x' ≤ g x') :
    GEx lev H v ω m n k x f ≤ GEx lev H v ω m n k x g := by
  induction n generalizing k x with
  | zero => exact h x
  | succ n ih => exact lintegral_mono fun y => ih (k+1) _

include hlm in
lemma GEx_add (ω : Ω) (m n k : ℕ) (x : ℕ → ℝ) (f g : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    GEx lev H v ω m n k x (fun z => f z + g z)
      = GEx lev H v ω m n k x f + GEx lev H v ω m n k x g := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    simp only [GEx, ih]
    exact lintegral_add_left
      ((GEx_meas lev H v hlm ω m n (k+1) f hf hv).comp (measurable_update x)) _

omit hv in
lemma GEx_mul (ω : Ω) (m n k : ℕ) (x : ℕ → ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (f : (ℕ → ℝ) → ℝ≥0∞) :
    GEx lev H v ω m n k x (fun z => c * f z) = c * GEx lev H v ω m n k x f := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih => simp only [GEx, ih]; exact lintegral_const_mul' _ _ hc

variable (hH0 : ∀ r, 0 ≤ H r) (hHm : Monotone H)
variable (hcausal : ∀ ω k (x x' : ℕ → ℝ), (∀ i < k, x' i = x i) → lev ω k x' = lev ω k x)
include hlm hH0 hHm hcausal

/-- Change of measure for a fixed seed. -/
lemma gauss_change_path (ω : Ω) (m M j : ℕ) (hmM : m ≤ M) (α : ℝ) (hα : 1 < α)
    (f : (ℕ → ℝ) → ℝ≥0∞) (hf : Measurable f) (hf01 : ∀ x, f x = 0 ∨ f x = 1)
    (n k : ℕ) (x : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hn : k + n = N)
    (hdec : ∀ (k' : ℕ) (z x' x'' : ℕ → ℝ), j < lev ω k' z → (∀ i < k', x' i = z i) →
      (∀ i < k', x'' i = z i) → f x' = f x'')
    (hinfo : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → f x' = 1 →
      (∑ i ∈ Ico k N, if lev ω i x' ≤ j then ginfo H v ((lev ω i x' : ℤ) - m) else 0) ≤ B) :
    GEx lev H v ω M n k x f
      ≤ ENNReal.ofReal (exp ((α-1) * B)) * (GEx lev H v ω m n k x f) ^ ((α-1)/α) := by
  have hα1 : 0 < α - 1 := by linarith
  have hβ : 0 < (α-1)/α := by positivity
  have hone : (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp ((α-1) * B)) := by
    rw [ENNReal.one_le_ofReal]; exact one_le_exp (by positivity)
  induction n generalizing k x B with
  | zero =>
    simp only [GEx]
    rcases hf01 x with h | h
    · simp [h]
    · rw [h, ENNReal.one_rpow, mul_one]
      exact one_le_ofReal_aux hα1.le hB
  | succ n ih =>
    by_cases hj : j < lev ω k x
    · have hc : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → f x' = f x := fun x' hx' =>
        hdec k x x' x hj hx' (fun _ _ => rfl)
      rw [GEx_const lev H v hv ω M (n+1) k x f _ hc, GEx_const lev H v hv ω m (n+1) k x f _ hc]
      have hB1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp ((α-1) * B)) :=
        one_le_ofReal_aux hα1.le hB
      rcases hf01 x with h | h
      · simp [h]
      · rw [h, ENNReal.one_rpow, mul_one]; exact hB1
    rw [not_lt] at hj
    by_cases hex : ∃ x' : ℕ → ℝ, (∀ i < k, x' i = x i) ∧ f x' = 1
    swap
    · have h0 : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → f x' = 0 := fun x' hx' =>
        (hf01 x').resolve_right (fun h => hex ⟨x', hx', h⟩)
      rw [GEx_const lev H v hv ω M (n+1) k x f _ h0]
      exact zero_le
    -- causality of the level at step k
    have hcaus : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → lev ω k x' = lev ω k x := hcausal ω k x
    set r : ℤ := (lev ω k x : ℤ) - m with hr
    set h := ginfo H v r with hh
    have hstep : ∀ x' : ℕ → ℝ, (∀ i < k, x' i = x i) → f x' = 1 →
        h + (∑ i ∈ Ico (k+1) N, if lev ω i x' ≤ j
          then ginfo H v ((lev ω i x' : ℤ) - m) else 0) ≤ B := by
      intro x' hx' hfx
      have h1 := hinfo x' hx' hfx
      rw [sum_eq_sum_Ico_succ_bot (show k < N by omega), hcaus x' hx', ite_eq_left hj] at h1
      exact h1
    have hBh : 0 ≤ B - h := by
      obtain ⟨x', hx', hfx⟩ := hex
      have h1 := hstep x' hx' hfx
      have h2 : 0 ≤ ∑ i ∈ Ico (k+1) N, if lev ω i x' ≤ j
          then ginfo H v ((lev ω i x' : ℤ) - m) else 0 :=
        sum_nonneg fun i _ => by
          split_ifs
          exacts [by unfold ginfo; positivity, le_rfl]
      linarith
    set Y : ℝ → ℝ≥0∞ := fun y => GEx lev H v ω m n (k+1) (Function.update x k y) f with hY
    have hYm : Measurable Y :=
      (GEx_meas lev H v hlm ω m n (k+1) f hf hv).comp (measurable_update x)
    have branch : ∀ y, GEx lev H v ω M n (k+1) (Function.update x k y) f
        ≤ ENNReal.ofReal (exp ((α-1) * (B-h))) * (Y y) ^ ((α-1)/α) := by
      intro y
      refine ih (k+1) _ (B-h) hBh (by omega) (fun x' hx' hfx => ?_)
        (one_le_ofReal_aux hα1.le hBh)
      have hag : ∀ i < k, x' i = x i := fun i hi => by
        rw [hx' i (by omega), Function.update_of_ne (by omega)]
      linarith [hstep x' hag hfx]
    set r' : ℤ := (lev ω k x : ℤ) - M with hr'
    have hsq : ((-H r') - (-H r))^2 / (2*v) ≤ h := by
      have h1 : H r' ≤ H r := hHm (by omega)
      have h2 := hH0 r'
      rw [hh]
      unfold ginfo
      gcongr ?_ / _
      nlinarith [hH0 r]
    simp only [GEx]
    rw [← hr, ← hr']
    calc ∫⁻ y, GEx lev H v ω M n (k+1) (Function.update x k y) f ∂(gaussianReal (-H r') v)
        ≤ ∫⁻ y, ENNReal.ofReal (exp ((α-1) * (B-h))) * (Y y) ^ ((α-1)/α)
            ∂(gaussianReal (-H r') v) := lintegral_mono branch
      _ = ENNReal.ofReal (exp ((α-1) * (B-h)))
            * ∫⁻ y, (Y y) ^ ((α-1)/α) ∂(gaussianReal (-H r') v) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (exp ((α-1) * (B-h)))
            * (ENNReal.ofReal (exp ((α-1) * (((-H r') - (-H r))^2 / (2*v))))
              * (∫⁻ y, Y y ∂(gaussianReal (-H r) v)) ^ ((α-1)/α)) := by
          gcongr
          exact gauss_step v hv (-H r) (-H r') α hα Y hYm
      _ ≤ ENNReal.ofReal (exp ((α-1) * B))
            * (∫⁻ y, Y y ∂(gaussianReal (-H r) v)) ^ ((α-1)/α) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hsq hα1.le]

/-! #### The Gaussian lower bound -/

variable (hmono : ∀ ω i (x : ℕ → ℝ), lev ω i x ≤ lev ω (i+1) x)

/-- Level `j` is left, after fewer than `k` steps, with type-`m` information `≤ c`. -/
def GBad (ω : Ω) (m j k : ℕ) (c : ℝ) (x : ℕ → ℝ) : Prop :=
  j < lev ω N x ∧ cdwell (fun i => lev ω i x) N j < k
    ∧ cinfo (ginfo H v) (fun i => lev ω i x) N m j ≤ c

/-- Type `m` is violated: a level below `m + S` was left too early. -/
def GViolated (κ : ℤ → ℕ) (S m : ℕ) (ω : Ω) (x : ℕ → ℝ) : Prop :=
  ∃ j, j < m + S ∧ j < lev ω N x ∧ cdwell (fun i => lev ω i x) N j < κ ((j:ℤ) - m)

omit hv hH0 hHm hcausal in
include hlm in
lemma GBad_meas (ω : Ω) (m j k : ℕ) (c : ℝ) :
    Measurable (fun x => ind (GBad lev H v N ω m j k c x)) := by
  classical
  refine measurable_ind {x | GBad lev H v N ω m j k c x} ?_
  have h1 : MeasurableSet {x : ℕ → ℝ | j < lev ω N x} :=
    hlm ω N (MeasurableSet.of_discrete (s := {l : ℕ | j < l}))
  have h2 : Measurable (fun x : ℕ → ℝ => cdwell (fun i => lev ω i x) N j) := by
    simp only [cdwell, card_filter]
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact (Measurable.of_discrete (f := fun l : ℕ => if l = j then 1 else 0)).comp (hlm ω i)
  have h3 : Measurable (fun x : ℕ → ℝ => cinfo (ginfo H v) (fun i => lev ω i x) N m j) := by
    unfold cinfo
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact (Measurable.of_discrete
      (f := fun l : ℕ => if l ≤ j then ginfo H v ((l:ℤ) - m) else 0)).comp (hlm ω i)
  exact h1.inter ((h2 (MeasurableSet.of_discrete (s := {d : ℕ | d < k}))).inter
    (measurableSet_le h3 measurable_const))

include hmono

/-- **Gaussian change of measure**: `P_M(Bad) ≤ e^{(α-1)c} P_m(Bad)^{(α-1)/α}`, `α > 1`. -/
theorem gauss_change (μ : Ω → ℝ≥0∞) (hμ1 : ∑ ω, μ ω = 1) (m M j k : ℕ) (hmM : m ≤ M)
    (c α : ℝ) (hc : 0 ≤ c) (hα : 1 < α) :
    GPr lev H v N μ M (fun ω x => ind (GBad lev H v N ω m j k c x))
      ≤ ENNReal.ofReal (exp ((α-1) * c))
        * (GPr lev H v N μ m (fun ω x => ind (GBad lev H v N ω m j k c x))) ^ ((α-1)/α) := by
  classical
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hβ : 0 ≤ (α-1)/α := by positivity
  have hmon : ∀ ω (x : ℕ → ℝ), Monotone (fun i => lev ω i x) := fun ω x =>
    monotone_nat_of_le_succ (fun i => hmono ω i x)
  set P : Ω → ℝ≥0∞ := fun ω => GEx lev H v ω m N 0 0 (fun x => ind (GBad lev H v N ω m j k c x))
    with hP
  have hfix : ∀ ω, GEx lev H v ω M N 0 0 (fun x => ind (GBad lev H v N ω m j k c x))
      ≤ ENNReal.ofReal (exp ((α-1) * c)) * (P ω) ^ ((α-1)/α) := by
    intro ω
    refine gauss_change_path lev H v N hv hlm hH0 hHm hcausal ω m M j hmM α hα _
      (GBad_meas lev H v N hlm ω m j k c) (fun x => ?_) N 0 0 c hc (by omega) ?_ ?_
    · unfold ind; split_ifs <;> simp
    · intro k' z x' x'' hj h1 h2
      have key : ∀ y : ℕ → ℝ, (∀ i < k', y i = z i) →
          (GBad lev H v N ω m j k c y ↔
            (if k' ≤ N then
              (cdwell (fun i => lev ω i z) k' j < k ∧ cinfo (ginfo H v) (fun i => lev ω i z) k' m j ≤ c)
            else GBad lev H v N ω m j k c z)) := by
        intro y hy
        have hearly : ∀ i ≤ k', lev ω i y = lev ω i z := fun i hi =>
          hcausal ω i z y (fun i' hi' => hy i' (by omega))
        split_ifs with hk
        · have hlate : ∀ i, k' ≤ i → j < lev ω i y := fun i hi => by
            have := hmon ω y hi
            have h3 := hearly k' le_rfl
            simp only at this
            omega
          have hd : cdwell (fun i => lev ω i y) N j = cdwell (fun i => lev ω i z) k' j := by
            unfold cdwell
            congr 1
            ext i
            simp only [mem_filter, mem_range]
            constructor
            · rintro ⟨_, h3⟩
              have : i < k' := by
                by_contra hcon
                have := hlate i (by omega)
                omega
              exact ⟨this, by rwa [hearly i this.le] at h3⟩
            · rintro ⟨h3, h4⟩
              exact ⟨by omega, by rwa [hearly i h3.le]⟩
          have hI : cinfo (ginfo H v) (fun i => lev ω i y) N m j
              = cinfo (ginfo H v) (fun i => lev ω i z) k' m j := by
            unfold cinfo
            rw [← sum_subset (range_mono hk)]
            · exact sum_congr rfl fun i hi => by simp only [hearly i (mem_range.1 hi).le]
            · intro i _ hi
              rw [mem_range, not_lt] at hi
              exact ite_eq_right (not_le.2 (hlate i hi))
          unfold GBad
          rw [hd, hI]
          exact and_iff_right (hlate N hk)
        · have e : ∀ i ≤ N, lev ω i y = lev ω i z := fun i hi => hearly i (by omega)
          have hd : cdwell (fun i => lev ω i y) N j = cdwell (fun i => lev ω i z) N j := by
            unfold cdwell
            exact congrArg card (filter_congr fun i hi => by
              simp only [e i (mem_range.1 hi).le])
          have hI : cinfo (ginfo H v) (fun i => lev ω i y) N m j
              = cinfo (ginfo H v) (fun i => lev ω i z) N m j := by
            unfold cinfo
            exact sum_congr rfl fun i hi => by simp only [e i (mem_range.1 hi).le]
          unfold GBad
          rw [hd, hI, e N le_rfl]
      have := (key x' h1).trans (key x'' h2).symm
      simp only [ind, this]
    · intro x' _ hx'
      have hb : GBad lev H v N ω m j k c x' := by
        by_contra h
        simp [ind, h] at hx'
      have := hb.2.2
      unfold cinfo at this
      rwa [← range_eq_Ico]
  unfold GPr
  refine (sum_le_sum fun ω _ => mul_le_mul_right (hfix ω) (μ ω)).trans ?_
  have e : ∑ ω, μ ω * (ENNReal.ofReal (exp ((α-1) * c)) * (P ω) ^ ((α-1)/α))
      = ENNReal.ofReal (exp ((α-1) * c)) * ∑ ω, μ ω ^ (1/α) * (μ ω * P ω) ^ ((α-1)/α) := by
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    have hsplit : μ ω = μ ω ^ (1/α) * μ ω ^ ((α-1)/α) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hβ]
      have : 1/α + (α-1)/α = 1 := by field_simp; ring
      rw [this, ENNReal.rpow_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ]
    conv_lhs => arg 1; rw [hsplit]
    ring
  rw [e]
  refine mul_le_mul_right ?_ _
  have hpq : α.HolderConjugate (α/(α-1)) := Real.HolderConjugate.conjExponent hα
  refine (ENNReal.inner_le_Lp_mul_Lq univ (fun ω => μ ω ^ (1/α))
    (fun ω => (μ ω * P ω) ^ ((α-1)/α)) hpq).trans (le_of_eq ?_)
  have h1 : ∀ ω, (μ ω ^ (1/α)) ^ α = μ ω := fun ω => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
  have h2 : ∀ ω, ((μ ω * P ω) ^ ((α-1)/α)) ^ (α/(α-1)) = μ ω * P ω := fun ω => by
    rw [← ENNReal.rpow_mul]
    have : (α-1)/α * (α/(α-1)) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  simp only [h1, h2, hμ1, ENNReal.one_rpow, one_mul, one_div_div]
  rfl

/-- **Discrete lower bound, Gaussian sensor.**  With `B = e^{(α-1)c} p^{(α-1)/α}` (any `α > 1`):
`κ s |T| (1 - B/(1-q)) ≤ N`. -/
theorem gauss_lower_bound (μ : Ω → ℝ≥0∞) (hμ1 : ∑ ω, μ ω = 1) (κ : ℤ → ℕ) (S M s : ℕ)
    (hs : s < S) (J c p q α : ℝ) (hc : 0 ≤ c) (hα : 1 < α) (hp : 0 ≤ p) (hq : q < 1)
    (hJ : ∀ n : ℕ, ∑ u ∈ range n, ginfo H v ((s:ℤ) - u) ≤ J) (hkJ : (κ s : ℝ) * J ≤ c)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ M)
    (safe : ∀ m ∈ T, GPr lev H v N μ m (fun ω x => ind (GViolated lev N κ S m ω x))
      ≤ ENNReal.ofReal p)
    (done : ENNReal.ofReal (1 - q)
      ≤ GPr lev H v N μ M (fun ω x => ind (M + S ≤ lev ω N x))) :
    (κ s : ℝ) * T.card * (1 - exp ((α-1) * c) * p ^ ((α-1)/α) / (1-q)) ≤ N := by
  classical
  set k := κ s with hk
  set B : ℝ := exp ((α-1) * c) * p ^ ((α-1)/α) with hB
  have hα1 : 0 < α - 1 := by linarith
  have hβ : 0 ≤ (α-1)/α := by positivity
  have hB0 : 0 ≤ B := mul_nonneg (exp_pos _).le (rpow_nonneg hp _)
  have hq' : 0 < 1 - q := by linarith
  have hbad : ∀ m ∈ T, GPr lev H v N μ M (fun ω x => ind (GBad lev H v N ω m (s+m) k c x))
      ≤ ENNReal.ofReal B := by
    intro m hm
    refine (gauss_change lev H v N hv hlm hH0 hHm hcausal hmono μ hμ1 m M (s+m) k (hT m hm)
      c α hc hα).trans ?_
    rw [hB, ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_rpow_of_nonneg hp hβ]
    refine mul_le_mul_right (ENNReal.rpow_le_rpow (le_trans ?_ (safe m hm)) hβ) _
    refine sum_le_sum fun ω _ => mul_le_mul_right (GEx_mono lev H v ω m N 0 0 _ _ fun x => ?_) _
    by_cases hb : GBad lev H v N ω m (s+m) k c x
    · have hV : GViolated lev N κ S m ω x := by
        refine ⟨s+m, by omega, hb.1, ?_⟩
        have e : (((s+m : ℕ)) : ℤ) - m = s := by omega
        rw [e]; exact hb.2.1
      simp [ind, hb, hV]
    · simp [ind, hb]
  set D : ℕ := k * T.card - N with hD
  have path : ∀ ω (x : ℕ → ℝ), (D:ℝ≥0∞) * ind (M + S ≤ lev ω N x)
      ≤ (k:ℝ≥0∞) * ∑ m ∈ T, ind (GBad lev H v N ω m (s+m) k c x) := by
    intro ω x
    by_cases hf : M + S ≤ lev ω N x
    swap
    · simp [ind, hf]
    have h1 := path_bound (ginfo H v) (fun r => by unfold ginfo; positivity)
      (fun a b hab => by
        unfold ginfo
        gcongr
        exacts [hH0 a, hHm hab])
      (fun i => lev ω i x) N M s k J c hJ hkJ T hT
      (fun m => GBad lev H v N ω m (s+m) k c x) (fun m hm hnb hd => by
        by_contra hcon
        have := hT m hm
        exact hnb ⟨show s+m < lev ω N x by omega, hd, not_lt.1 hcon⟩)
    have h2 : D ≤ k * (T.filter (fun m => GBad lev H v N ω m (s+m) k c x)).card := by
      have := h1.trans (Nat.add_le_add_right (ctime_le _ _ _) _)
      omega
    have e : ∑ m ∈ T, ind (GBad lev H v N ω m (s+m) k c x)
        = ((T.filter (fun m => GBad lev H v N ω m (s+m) k c x)).card : ℝ≥0∞) := by
      simp only [ind, sum_boole]
    rw [e, show ind (M + S ≤ lev ω N x) = 1 from ite_eq_left hf, mul_one]
    exact_mod_cast h2
  have hsum : ∀ ω (t : Finset ℕ),
      GEx lev H v ω M N 0 0 (fun x => ∑ m ∈ t, ind (GBad lev H v N ω m (s+m) k c x))
        = ∑ m ∈ t, GEx lev H v ω M N 0 0 (fun x => ind (GBad lev H v N ω m (s+m) k c x)) := by
    intro ω t
    induction t using Finset.induction_on with
    | empty => simpa using GEx_const lev H v hv ω M N 0 0 (fun _ => 0) 0 (fun _ _ => rfl)
    | insert a t ha ih =>
      simp only [sum_insert ha]
      rw [GEx_add lev H v hv hlm ω M N 0 0 _ _ (GBad_meas lev H v N hlm ω a (s+a) k c), ih]
  have step : (D:ℝ≥0∞) * GPr lev H v N μ M (fun ω x => ind (M + S ≤ lev ω N x))
      ≤ (k:ℝ≥0∞) * ∑ m ∈ T,
          GPr lev H v N μ M (fun ω x => ind (GBad lev H v N ω m (s+m) k c x)) := by
    unfold GPr
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum, mul_left_comm (D:ℝ≥0∞), mul_left_comm (k:ℝ≥0∞), ← hsum,
      ← GEx_mul lev H v ω M N 0 0 _ (ENNReal.natCast_ne_top _),
      ← GEx_mul lev H v ω M N 0 0 _ (ENNReal.natCast_ne_top _)]
    exact mul_le_mul_right (GEx_mono lev H v ω M N 0 0 _ _ (path ω)) _
  have main : (D:ℝ≥0∞) * ENNReal.ofReal (1-q) ≤ (k:ℝ≥0∞) * (T.card * ENNReal.ofReal B) := by
    refine (mul_le_mul_right done _).trans (step.trans (mul_le_mul_right ?_ _))
    refine (sum_le_sum hbad).trans_eq ?_
    rw [sum_const, nsmul_eq_mul]
  have mainR : (D:ℝ) * (1-q) ≤ (k:ℝ) * (T.card * B) := by
    rw [← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_natCast T.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at main
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 main
  have hDr : (k:ℝ) * T.card - N ≤ D := by
    have : k * T.card ≤ D + N := by omega
    have : (k:ℝ) * T.card ≤ D + N := by exact_mod_cast this
    linarith
  have h3 : (k:ℝ) * T.card - N ≤ (k:ℝ) * (T.card * B) / (1-q) :=
    (le_div_iff₀ hq').2 ((mul_le_mul_of_nonneg_right hDr hq'.le).trans mainR)
  have h4 : (k:ℝ) * T.card * (1 - B / (1-q))
      = (k:ℝ) * T.card - (k:ℝ) * (T.card * B) / (1-q) := by ring
  rw [h4]; linarith

omit [Fintype Ω] hv hlm hH0 hHm hcausal hmono in
/-- The optimal `α`: with `p = e^{-L}` and `0 < c < L`, `B = exp (-(√L - √c)²)`. -/
lemma gauss_B (L c : ℝ) (hc : 0 < c) (hcL : c < L) :
    1 < √L / √c ∧ exp ((√L / √c - 1) * c) * (exp (-L)) ^ ((√L / √c - 1) / (√L / √c))
      = exp (-(√L - √c)^2) := by
  have hL : 0 < L := hc.trans hcL
  have h1 : 0 < √c := sqrt_pos.2 hc
  have h2 : √c < √L := sqrt_lt_sqrt hc.le hcL
  refine ⟨(one_lt_div h1).2 h2, ?_⟩
  rw [← exp_mul, ← exp_add]
  congr 1
  have h3 : √L ^ 2 = L := sq_sqrt hL.le
  have h4 : √c ^ 2 = c := sq_sqrt hc.le
  have h5 : √L ≠ 0 := (h1.trans h2).ne'
  have h6 : √c ≠ 0 := h1.ne'
  generalize √L = a at *
  generalize √c = b at *
  subst h3 h4
  field_simp
  ring

end Gauss

/-! ### Non-vacuity of the Gaussian hypotheses -/

example (k S M : ℕ) (hk : 0 < k) (v : ℝ≥0) (hv : v ≠ 0) :
    let lev : Unit → ℕ → (ℕ → ℝ) → ℕ := fun _ i _ => i / k
    (∀ ω i, Measurable (lev ω i)) ∧ (∀ ω i (x x' : ℕ → ℝ), (∀ j < i, x' j = x j) →
      lev ω i x' = lev ω i x) ∧ (∀ ω i x, lev ω i x ≤ lev ω (i+1) x) ∧
    (∀ m ≤ M, GPr lev (fun _ => 0) v (k*(M+S)) (fun _ => 1) m
        (fun ω x => ind (GViolated lev (k*(M+S)) (fun _ => k) S m ω x)) ≤ 0) ∧
    (1:ℝ≥0∞) ≤ GPr lev (fun _ => 0) v (k*(M+S)) (fun _ => 1) M
        (fun ω x => ind (M + S ≤ lev ω (k*(M+S)) x)) := by
  intro lev
  have hfin : ∀ x : ℕ → ℝ, lev () (k*(M+S)) x = M+S := fun _ => Nat.mul_div_cancel_left _ hk
  refine ⟨fun _ _ => measurable_const, fun _ _ _ _ _ => rfl,
    fun _ i _ => Nat.div_le_div_right (Nat.le_succ i), fun m hm => ?_, ?_⟩
  · unfold GPr
    rw [Fintype.sum_unique, one_mul]
    refine (GEx_const lev _ v hv _ _ _ 0 0 _ 0 fun x _ => ?_).le
    refine ite_eq_right ?_
    rintro ⟨j, _, hj, hd⟩
    have hj' : j < M+S := by
      have := hfin x
      simp only [lev] at hj this
      omega
    have hdw : k ≤ cdwell (fun i => lev () i x) (k*(M+S)) j := by
      unfold cdwell
      have hsub : Finset.Ico (k*j) (k*j+k) ⊆ (range (k*(M+S))).filter (fun i => i / k = j) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        have h2 : k*j+k ≤ k*(M+S) := by
          have : k*(j+1) ≤ k*(M+S) := Nat.mul_le_mul_left _ hj'
          rwa [Nat.mul_add, Nat.mul_one] at this
        rw [mem_filter, mem_range]
        exact ⟨by omega, Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hi.1)
          (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact hi.2)⟩
      have := card_le_card hsub
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact absurd (lt_of_lt_of_le hd hdw) (lt_irrefl _)
  · unfold GPr
    rw [Fintype.sum_unique, one_mul]
    refine (GEx_const lev _ v hv _ _ _ 0 0 _ 1 fun x _ => ?_).ge
    exact ite_eq_left (show M + S ≤ lev () (k*(M+S)) x by rw [hfin x])

end DiscreteLowerBound
