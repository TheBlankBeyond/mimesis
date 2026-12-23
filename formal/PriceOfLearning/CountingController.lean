import PriceOfLearning.DiscreteLowerBound

/-!
# A controller for the Bernoulli sensor

An explicit likelihood-ratio exclusion controller in the model of `DiscreteLowerBound`, with non-asymptotic safety,
liveness and completion bounds. Types are `0, ..., M`.
-/

open Finset Real
open DiscreteLowerBound (Ex Pr Exp Violated dwell final cdwell)

namespace CountingController

variable (θ : ℤ → ℝ) (κ : ℤ → ℕ) (ρ : ℤ → ℤ) (S M k : ℕ) (p : ℝ)

/-- The reference used in the theorems: `Δ` levels below the tested type, capped at `s1 - Δ`. -/
def capRef (Δ s1 : ℕ) (r : ℤ) : ℤ := min r s1 - Δ

/-- Likelihood of observation `b` at relative level `r`. -/
def lik (r : ℤ) (b : Bool) : ℝ := if b then θ r else 1 - θ r

/-- Bhattacharyya coefficient between relative levels `r` and `ρ r`. -/
noncomputable def bc (r : ℤ) : ℝ :=
  Real.sqrt (θ r * θ (ρ r)) + Real.sqrt ((1 - θ r) * (1 - θ (ρ r)))

noncomputable def info (r : ℤ) : ℝ := - Real.log (bc θ ρ r)

noncomputable def J (t : ℕ) : ℝ := ∑ r ∈ range t, info θ ρ r

/-- Controller state: level, steps spent there, likelihood ratios, exclusion flags, information. -/
structure St where
  j : ℕ
  c : ℕ
  Lr : ℕ → ℝ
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
noncomputable def step (s : St) (b : Bool) : St :=
  let Lr' := fun a : ℕ => s.Lr a * (lik θ (ρ ((s.j:ℤ) - a)) b / lik θ ((s.j:ℤ) - a) b)
  let x' := fun a : ℕ => s.x a ∨ 1 / p ≤ Lr' a
  let acc' := fun a : ℕ => s.acc a + info θ ρ ((s.j:ℤ) - a)
  if tau κ S M k x' s.j ≤ s.c + 1 then ⟨s.j + 1, 0, Lr', x', acc'⟩
  else ⟨s.j, s.c + 1, Lr', x', acc'⟩

noncomputable def st (l : List Bool) : St :=
  l.foldl (step θ κ ρ S M k p) ⟨0, 0, fun _ => 1, fun _ => False, fun _ => 0⟩

/-- The controller. -/
noncomputable def lev (_ : Unit) (l : List Bool) : ℕ := (st θ κ ρ S M k p l).j

local notation "ST" => st θ κ ρ S M k p
local notation "T" => tau κ S M k
local notation "LEV" => lev θ κ ρ S M k p

lemma st_append (l : List Bool) (b : Bool) :
    ST (l ++ [b]) = step θ κ ρ S M k p (ST l) b := by
  unfold st; rw [List.foldl_append]; rfl

lemma st_Lr (l : List Bool) (b : Bool) (a : ℕ) :
    (ST (l ++ [b])).Lr a
      = (ST l).Lr a * (lik θ (ρ (((ST l).j:ℤ) - a)) b / lik θ (((ST l).j:ℤ) - a) b) := by
  rw [st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_x (l : List Bool) (b : Bool) (a : ℕ) :
    (ST (l ++ [b])).x a ↔ (ST l).x a ∨ 1 / p ≤ (ST (l ++ [b])).Lr a := by
  rw [st_Lr, st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_acc (l : List Bool) (b : Bool) (a : ℕ) :
    (ST (l ++ [b])).acc a = (ST l).acc a + info θ ρ (((ST l).j:ℤ) - a) := by
  rw [st_append]; unfold step; dsimp only; split_ifs <;> rfl

lemma st_step (l : List Bool) (b : Bool) :
    (T (ST (l ++ [b])).x (ST l).j ≤ (ST l).c + 1 ∧
        (ST (l ++ [b])).j = (ST l).j + 1 ∧ (ST (l ++ [b])).c = 0) ∨
      (¬ T (ST (l ++ [b])).x (ST l).j ≤ (ST l).c + 1 ∧
        (ST (l ++ [b])).j = (ST l).j ∧ (ST (l ++ [b])).c = (ST l).c + 1) := by
  rw [st_append]; unfold step; dsimp only
  split_ifs with h
  · exact Or.inl ⟨h, rfl, rfl⟩
  · exact Or.inr ⟨h, rfl, rfl⟩

lemma lev_mono (ω : Unit) (l t : List Bool) : LEV ω l ≤ LEV ω (l ++ t) := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    refine ih.trans ?_
    rw [← List.append_assoc]
    unfold lev
    rcases st_step θ κ ρ S M k p (l ++ t) b with h | h <;> omega

lemma x_mono (l t : List Bool) (a : ℕ) (h : (ST l).x a) : (ST (l ++ t)).x a := by
  induction t using List.reverseRecOn with
  | nil => simpa
  | append_singleton t b ih =>
    rw [← List.append_assoc, st_x]; exact Or.inl ih

lemma x_take (l : List Bool) {n n' : ℕ} (h : n ≤ n') (a : ℕ) (hx : (ST (l.take n)).x a) :
    (ST (l.take n')).x a := by
  have e : l.take n' = l.take n ++ (l.take n').drop n := by
    conv_lhs => rw [← List.take_append_drop n (l.take n')]
    rw [List.take_take, min_eq_left h]
  rw [e]; exact x_mono θ κ ρ S M k p _ _ a hx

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
noncomputable def dw (l : List Bool) (j : ℕ) : ℕ := cdwell (fun i => (ST (l.take i)).j) l.length j

lemma dw_append (l : List Bool) (b : Bool) (j : ℕ) :
    dw θ κ ρ S M k p (l ++ [b]) j
      = dw θ κ ρ S M k p l j + if (ST l).j = j then 1 else 0 := by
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
structure Inv (l : List Bool) : Prop where
  cur : (ST l).c = dw θ κ ρ S M k p l (ST l).j
  lt : (ST l).c < T (ST l).x (ST l).j
  fut : ∀ j, (ST l).j < j → dw θ κ ρ S M k p l j = 0
  past : ∀ j < (ST l).j, ∃ n < l.length,
    dw θ κ ρ S M k p l j ≤ T (ST (l.take n)).x j ∧ (ST (l.take n)).j = j ∧
    T (ST (l.take (n+1))).x j ≤ dw θ κ ρ S M k p l j
  len : l.length = ∑ j ∈ range (ST l).j, dw θ κ ρ S M k p l j + (ST l).c

lemma inv (hκ : Monotone κ) (hk : 1 ≤ k) (l : List Bool) : Inv θ κ ρ S M k p l := by
  have hT : ∀ x j, 0 < T x j := fun x j => lt_of_lt_of_le hk (le_max_left _ _)
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : ∀ j, dw θ κ ρ S M k p [] j = 0 := fun j => by simp [dw, cdwell]
    refine ⟨?_, hT _ _, fun j _ => h0 j, fun j hj => ?_, ?_⟩
    · rw [h0]; rfl
    · exact absurd hj (Nat.not_lt_zero j)
    · show 0 = ∑ j ∈ range 0, _ + 0
      simp
  | append_singleton l b ih =>
    have hxm : ∀ a, (ST l).x a → (ST (l ++ [b])).x a := fun a h =>
      x_mono θ κ ρ S M k p l [b] a h
    have hda := dw_append θ κ ρ S M k p l b
    have hlen : (l ++ [b]).length = l.length + 1 := by simp
    have htake : ∀ n ≤ l.length, (l ++ [b]).take n = l.take n := fun n hn =>
      List.take_append_of_le_length hn
    have hfull : (l ++ [b]).take (l.length + 1) = l ++ [b] :=
      List.take_of_length_le (by simp)
    have hcur : dw θ κ ρ S M k p (l ++ [b]) (ST l).j = (ST l).c + 1 := by
      rw [hda, if_pos rfl, ih.cur]
    have hold : ∀ j, j ≠ (ST l).j →
        dw θ κ ρ S M k p (l ++ [b]) j = dw θ κ ρ S M k p l j := fun j hj => by
      rw [hda, if_neg (Ne.symm hj), add_zero]
    have hsum : ∑ j ∈ range (ST l).j, dw θ κ ρ S M k p (l ++ [b]) j
        = ∑ j ∈ range (ST l).j, dw θ κ ρ S M k p l j :=
      sum_congr rfl (fun j hj => hold j (ne_of_lt (mem_range.1 hj)))
    have hpast : ∀ j < (ST l).j, ∃ n < (l ++ [b]).length,
        dw θ κ ρ S M k p (l ++ [b]) j ≤ T (ST ((l ++ [b]).take n)).x j ∧
        (ST ((l ++ [b]).take n)).j = j ∧
        T (ST ((l ++ [b]).take (n+1))).x j ≤ dw θ κ ρ S M k p (l ++ [b]) j := by
      intro j hj
      obtain ⟨n, hn, h1, h2, h3⟩ := ih.past j hj
      refine ⟨n, by omega, ?_⟩
      rw [hold j (ne_of_lt hj), htake n hn.le, htake (n+1) hn]
      exact ⟨h1, h2, h3⟩
    rcases st_step θ κ ρ S M k p l b with ⟨h, hj, hc⟩ | ⟨h, hj, hc⟩
    · have hnext : dw θ κ ρ S M k p (l ++ [b]) ((ST l).j + 1) = 0 := by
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

/-! ### Supermartingales on the path tree -/

lemma Ex_super (m : ℕ) (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (B f : List Bool → ℝ)
    (hB : ∀ l, θ (((ST l).j:ℤ) - m) * B (l ++ [true])
      + (1 - θ (((ST l).j:ℤ) - m)) * B (l ++ [false]) ≤ B l) :
    ∀ n l, (∀ o : List Bool, o.length = l.length + n → f o ≤ B o) →
      Ex LEV θ () m n l f ≤ B l := by
  intro n
  induction n with
  | zero => intro l hf; exact hf l rfl
  | succ n ih =>
    intro l hf
    have h : ∀ b, Ex LEV θ () m n (l ++ [b]) f ≤ B (l ++ [b]) := fun b =>
      ih _ (fun o ho => hf o (by rw [ho]; simp; omega))
    refine le_trans ?_ (hB l)
    refine add_le_add (mul_le_mul_of_nonneg_left (h true) (hθ0 _))
      (mul_le_mul_of_nonneg_left (h false) ?_)
    have := hθ1 (((ST l).j:ℤ) - m)
    simp only [lev]; linarith

lemma Lr_nonneg (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (a : ℕ) (l : List Bool) :
    0 ≤ (ST l).Lr a := by
  have hl : ∀ r b, 0 ≤ lik θ r b := fun r b => by
    unfold lik; split_ifs
    · exact hθ0 r
    · linarith [hθ1 r]
  induction l using List.reverseRecOn with
  | nil => exact zero_le_one
  | append_singleton l b ih =>
    rw [st_Lr]; exact mul_nonneg ih (div_nonneg (hl _ _) (hl _ _))

/-! ### Safety -/

open Classical in
/-- Ville: the true type is excluded with probability at most `p`. -/
lemma excluded_prob (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hp : 0 < p) (hp1 : p < 1)
    (m N : ℕ) :
    Ex LEV θ () m N [] (fun o => if (ST o).x m then 1 else 0) ≤ p := by
  set B : List Bool → ℝ := fun l => if (ST l).x m then 1 else p * (ST l).Lr m with hBd
  have hB : ∀ l, θ (((ST l).j:ℤ) - m) * B (l ++ [true])
      + (1 - θ (((ST l).j:ℤ) - m)) * B (l ++ [false]) ≤ B l := by
    intro l
    set r : ℤ := ((ST l).j:ℤ) - m with hr
    by_cases hx : (ST l).x m
    · have h1 : ∀ b, B (l ++ [b]) = 1 := fun b =>
        if_pos (x_mono θ κ ρ S M k p l [b] m hx)
      have h2 : B l = 1 := if_pos hx
      rw [h1, h1, h2]; linarith
    · have h2 : B l = p * (ST l).Lr m := if_neg hx
      have hb : ∀ b, B (l ++ [b]) ≤ p * ((ST l).Lr m * (lik θ (ρ r) b / lik θ r b)) := by
        intro b
        have e := st_Lr θ κ ρ S M k p l b m
        rw [← hr] at e
        rw [← e]
        show (if (ST (l ++ [b])).x m then (1:ℝ) else p * (ST (l ++ [b])).Lr m) ≤ _
        split_ifs with h
        · rw [st_x] at h
          have h' := h.resolve_left hx
          rw [div_le_iff₀ hp] at h'
          linarith
        · exact le_rfl
      have hL := Lr_nonneg θ κ ρ S M k p hθ0 hθ1 m l
      have t0 := hθ0 r
      have t1 : 0 < 1 - θ r := by linarith [hθ1 r]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hb true) t0)
        (mul_le_mul_of_nonneg_left (hb false) t1.le)) ?_
      rw [h2]
      simp only [lik, if_true, Bool.false_eq_true, if_false]
      have h3 : θ r * (θ (ρ r) / θ r) ≤ θ (ρ r) := by
        rcases t0.lt_or_eq with h | h
        · rw [mul_div_cancel₀ _ h.ne']
        · rw [← h, zero_mul]; exact hθ0 _
      have h4 : (1 - θ r) * ((1 - θ (ρ r)) / (1 - θ r)) = 1 - θ (ρ r) :=
        mul_div_cancel₀ _ t1.ne'
      have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hp.le hL)
      have h6 := congrArg (fun z => p * (ST l).Lr m * z) h4
      nlinarith
  refine (Ex_super θ κ ρ S M k p m hθ0 hθ1 B _ hB N [] (fun o _ => ?_)).trans ?_
  · show (if (ST o).x m then (1:ℝ) else 0) ≤ if (ST o).x m then 1 else p * (ST o).Lr m
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hp.le (Lr_nonneg θ κ ρ S M k p hθ0 hθ1 m o)
  · show (if (ST []).x m then (1:ℝ) else p * (ST []).Lr m) ≤ p
    rw [if_neg (show ¬ (ST []).x m from id)]
    show p * 1 ≤ p
    rw [mul_one]

lemma dwell_eq (N j : ℕ) (o : List Bool) (ho : o.length = N) :
    dwell LEV N () j o = dw θ κ ρ S M k p o j := by
  subst ho; rfl

lemma final_eq (N : ℕ) (o : List Bool) (ho : o.length = N) : final LEV N () o = (ST o).j := by
  unfold final lev; rw [← ho, List.take_length]

open Classical in
/-- Monotonicity of `Ex` on lists of the right length. -/
lemma Ex_le (m : ℕ) (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (f g : List Bool → ℝ) :
    ∀ n l, (∀ o : List Bool, o.length = l.length + n → f o ≤ g o) →
      Ex LEV θ () m n l f ≤ Ex LEV θ () m n l g := by
  intro n
  induction n with
  | zero => intro l h; exact h l rfl
  | succ n ih =>
    intro l h
    have h' : ∀ b, Ex LEV θ () m n (l ++ [b]) f ≤ Ex LEV θ () m n (l ++ [b]) g := fun b =>
      ih _ (fun o ho => h o (by rw [ho]; simp; omega))
    refine add_le_add (mul_le_mul_of_nonneg_left (h' true) (hθ0 _))
      (mul_le_mul_of_nonneg_left (h' false) ?_)
    linarith [hθ1 ((LEV () l:ℤ) - m)]

/-- **Safety.** -/
theorem safety (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hκ : Monotone κ) (hk : 1 ≤ k)
    (hp : 0 < p) (hp1 : p < 1) (m N : ℕ) (hm : m ≤ M) :
    Pr (fun _ => 1) LEV θ N m (Violated LEV N κ S m) ≤ p := by
  classical
  unfold Pr Exp
  rw [Fintype.sum_unique, one_mul]
  refine le_trans (Ex_le θ κ ρ S M k p m hθ0 hθ1 _ _ N [] (fun o ho => ?_))
    (excluded_prob θ κ ρ S M k p hθ0 hθ1 hp hp1 m N)
  have hoN : o.length = N := by simpa using ho
  show (if Violated LEV N κ S m () o then (1:ℝ) else 0) ≤ if (ST o).x m then 1 else 0
  by_cases hx : (ST o).x m
  · rw [if_pos hx]; split_ifs <;> norm_num
  rw [if_neg hx, if_neg]
  rintro ⟨j, hjS, hjf, hd⟩
  rw [final_eq θ κ ρ S M k p N o hoN] at hjf
  rw [dwell_eq θ κ ρ S M k p N j o hoN] at hd
  obtain ⟨n, hn, -, -, h3⟩ := (inv θ κ ρ S M k p hκ hk o).past j hjf
  have hxn : ¬ (ST (o.take (n+1))).x m := fun h => by
    have := x_take θ κ ρ S M k p o (n := n+1) (n' := o.length) hn m h
    rw [List.take_length] at this; exact hx this
  have h1 := mhat_le M (x := (ST (o.take (n+1))).x) hxn
  have h2 : κ ((j:ℤ) - m) ≤ T (ST (o.take (n+1))).x j :=
    le_trans (hκ (le_min (by omega) (by omega))) (le_max_right _ _)
  omega

/-! ### Liveness -/

lemma bc_pos (hθ1 : ∀ r, θ r < 1) (r : ℤ) : 0 < bc θ ρ r := by
  have : 0 < (1 - θ r) * (1 - θ (ρ r)) :=
    mul_pos (by linarith [hθ1 r]) (by linarith [hθ1 (ρ r)])
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 this)

lemma bc_le_one (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (r : ℤ) : bc θ ρ r ≤ 1 := by
  have h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a * b) ≤ (a + b) / 2 := fun a b ha hb => by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (a - b)]
  have h1 := h (θ r) (θ (ρ r)) (hθ0 _) (hθ0 _)
  have h2 := h (1 - θ r) (1 - θ (ρ r)) (by linarith [hθ1 r]) (by linarith [hθ1 (ρ r)])
  unfold bc; linarith

lemma info_nonneg (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (r : ℤ) : 0 ≤ info θ ρ r := by
  have := Real.log_nonpos (bc_pos θ ρ hθ1 r).le (bc_le_one θ ρ hθ0 hθ1 r)
  unfold info; linarith

/-- One-step inequality: truth below the reference, reference below the tested type. -/
lemma sqrt_step {t q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (hq : q < 1) (htr : t ≤ r) :
    t * Real.sqrt (q / r) + (1 - t) * Real.sqrt ((1 - q) / (1 - r))
      ≤ Real.sqrt (q * r) + Real.sqrt ((1 - q) * (1 - r)) := by
  have hr1 : 0 < 1 - r := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le hr hrq
  have hq1 : 0 < 1 - q := by linarith
  have e1 : Real.sqrt (q * r) = r * Real.sqrt (q / r) := by
    have : q * r = r ^ 2 * (q / r) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have e2 : Real.sqrt ((1 - q) * (1 - r)) = (1 - r) * Real.sqrt ((1 - q) / (1 - r)) := by
    have : (1 - q) * (1 - r) = (1 - r) ^ 2 * ((1 - q) / (1 - r)) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr1.le]
  have h : Real.sqrt ((1 - q) / (1 - r)) ≤ Real.sqrt (q / r) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hr1 hr]; nlinarith
  rw [e1, e2]
  nlinarith [mul_nonneg (sub_nonneg.2 htr) (sub_nonneg.2 h)]

/-- Bhattacharyya coefficient decreases as the upper probability moves away. -/
lemma bc_mono {q a b : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a) (hab : a ≤ b) (hb : b < 1) :
    Real.sqrt (b * q) + Real.sqrt ((1 - b) * (1 - q))
      ≤ Real.sqrt (a * q) + Real.sqrt ((1 - a) * (1 - q)) := by
  have ha0 : 0 ≤ a := hq.trans hqa
  have hb0 : 0 ≤ b := ha0.trans hab
  have ha1 : 0 ≤ 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hq1 : 0 ≤ 1 - q := by linarith
  rw [Real.sqrt_mul hb0, Real.sqrt_mul hb1.le, Real.sqrt_mul ha0, Real.sqrt_mul ha1]
  set x := Real.sqrt a with hx
  set y := Real.sqrt b with hy
  set u := Real.sqrt (1 - a) with hu
  set v := Real.sqrt (1 - b) with hv
  set c := Real.sqrt q with hc
  set d := Real.sqrt (1 - q) with hd
  have h1 : c * u ≤ d * x := by
    rw [hc, hu, hd, hx, ← Real.sqrt_mul hq, ← Real.sqrt_mul hq1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : c * v ≤ d * y := by
    rw [hc, hv, hd, hy, ← Real.sqrt_mul hq, ← Real.sqrt_mul hq1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ex : x ^ 2 = a := Real.sq_sqrt ha0
  have ey : y ^ 2 = b := Real.sq_sqrt hb0
  have eu : u ^ 2 = 1 - a := Real.sq_sqrt ha1
  have ev : v ^ 2 = 1 - b := Real.sq_sqrt hb1.le
  have hxy : x ≤ y := Real.sqrt_le_sqrt hab
  have hvu : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hv0 : 0 < v := Real.sqrt_pos.2 hb1
  have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have key : (y - x) * (x + y) = (u - v) * (u + v) := by nlinarith
  have h3 : c * (u + v) ≤ d * (x + y) := by nlinarith
  have h4 : c * (y - x) * ((x + y) * (u + v)) ≤ d * (u - v) * ((x + y) * (u + v)) := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.2 hvu) (add_nonneg hu0.le hv0.le))
    have e : c * (y - x) * ((x + y) * (u + v)) = (u - v) * (u + v) * (c * (u + v)) := by
      rw [← key]; ring
    nlinarith
  rcases (add_nonneg hx0 hy0).lt_or_eq with h | h
  · have := le_of_mul_le_mul_right h4 (mul_pos h (add_pos hu0 hv0))
    nlinarith
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    have hc' : c = 0 := by
      have : c * u ≤ 0 := by rwa [hx', mul_zero] at h1
      nlinarith
    rw [hx', hy', hc']; nlinarith

lemma info_cap_mono (Δ s1 : ℕ) (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (t : ℕ) (ht : s1 ≤ t) : info θ (capRef Δ s1) s1 ≤ info θ (capRef Δ s1) t := by
  have e1 : capRef Δ s1 (t:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
  have e2 : capRef Δ s1 (s1:ℤ) = (s1:ℤ) - Δ := by unfold capRef; omega
  unfold info
  refine neg_le_neg (Real.log_le_log (bc_pos θ _ hθ1 _) ?_)
  unfold bc; rw [e1, e2]
  exact bc_mono (hθ0 _) (hθm (by omega)) (hθm (by exact_mod_cast ht)) (hθ1 _)

open Classical in
/-- **Liveness core.**  While the controller is at a level `≤ jm` the truth is below the reference
of type `a`.  The probability that at such a time `a` is still unexcluded while its accumulated
information is at least `need` is at most `exp(-need)/sqrt p`. -/
lemma live_prob (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ) (hp : 0 < p)
    (hp1 : p < 1) (hρ : ∀ r, ρ r ≤ r) (m a N jm : ℕ)
    (htruth : ∀ j : ℕ, j ≤ jm → θ ((j:ℤ) - m) ≤ θ (ρ ((j:ℤ) - a))) (need : ℝ) :
    Ex LEV θ () m N [] (fun o =>
        if ∃ n ≤ o.length, (ST (o.take n)).j ≤ jm ∧ ¬ (ST (o.take n)).x a
          ∧ need ≤ (ST (o.take n)).acc a then 1 else 0)
      ≤ Real.sqrt (1 / p) * Real.exp (- need) := by
  set E : List Bool → Prop := fun o =>
    ∃ n ≤ o.length, (ST (o.take n)).j ≤ jm ∧ ¬ (ST (o.take n)).x a
      ∧ need ≤ (ST (o.take n)).acc a with hE
  set φ : List Bool → ℝ := fun l =>
    Real.sqrt (1 / (p * (ST l).Lr a)) * Real.exp ((ST l).acc a - need) with hφ
  set B : List Bool → ℝ := fun l =>
    if E l then 1 else if jm < (ST l).j then 0 else if (ST l).x a then 0
    else if (ST l).Lr a = 0 then 1 else φ l with hBd
  have hφ0 : ∀ l, 0 ≤ φ l := fun l => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  -- an unexcluded type has ratio below `1/p`
  have hlt : ∀ l, ¬ (ST l).x a → p * (ST l).Lr a < 1 := by
    intro l hx
    induction l using List.reverseRecOn with
    | nil => show p * 1 < 1; rwa [mul_one]
    | append_singleton l b _ =>
      rw [st_x, not_or, not_le, lt_div_iff₀ hp] at hx
      rw [mul_comm]; exact hx.2
  have h1φ : ∀ l, ¬ (ST l).x a → need ≤ (ST l).acc a → 0 < (ST l).Lr a → 1 ≤ φ l := by
    intro l hx hn hL
    have h1 : 1 ≤ Real.sqrt (1 / (p * (ST l).Lr a)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_pow, le_div_iff₀ (mul_pos hp hL), one_mul]
      exact (hlt l hx).le
    have h2 : 1 ≤ Real.exp ((ST l).acc a - need) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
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
  have hB : ∀ l, θ (((ST l).j:ℤ) - m) * B (l ++ [true])
      + (1 - θ (((ST l).j:ℤ) - m)) * B (l ++ [false]) ≤ B l := by
    intro l
    have t0 := hθ0 (((ST l).j:ℤ) - m)
    have t1 : 0 ≤ 1 - θ (((ST l).j:ℤ) - m) := by linarith [hθ1 (((ST l).j:ℤ) - m)]
    by_cases hEl : E l
    · have h1 : ∀ b, B (l ++ [b]) = 1 := fun b => if_pos ((hEapp l b).2 (Or.inl hEl))
      have h2 : B l = 1 := if_pos hEl
      rw [h1, h1, h2]; linarith
    by_cases hfar : jm < (ST l).j
    · have h1 : ∀ b, B (l ++ [b]) = 0 := fun b => by
        have hm' : (ST l).j ≤ (ST (l ++ [b])).j := lev_mono θ κ ρ S M k p () l [b]
        have hfar' : jm < (ST (l ++ [b])).j := lt_of_lt_of_le hfar hm'
        have : ¬ E (l ++ [b]) := fun h => by
          rcases (hEapp l b).1 h with h | h
          · exact hEl h
          · exact absurd h.1 (not_le.2 hfar')
        simp only [hBd, if_neg this, if_pos hfar']
      have h2 : B l = 0 := by simp only [hBd, if_neg hEl, if_pos hfar]
      rw [h1, h1, h2]; simp
    rw [not_lt] at hfar
    by_cases hx : (ST l).x a
    · have h1 : ∀ b, B (l ++ [b]) = 0 := fun b => by
        have hx' := x_mono θ κ ρ S M k p l [b] a hx
        have : ¬ E (l ++ [b]) := fun h => by
          rcases (hEapp l b).1 h with h | h
          · exact hEl h
          · exact h.2.1 hx'
        simp only [hBd, if_neg this, if_pos hx', ite_self]
      have h2 : B l = 0 := by simp only [hBd, if_neg hEl, if_pos hx, ite_self]
      rw [h1, h1, h2]; simp
    have hL0 := Lr_nonneg θ κ ρ S M k p hθ0 hθ1 a l
    rcases hL0.lt_or_eq with hL | hL
    swap
    · have h2 : B l = 1 := by
        simp only [hBd, if_neg hEl, if_neg (not_lt.2 hfar), if_neg hx, if_pos hL.symm]
      have h1 : ∀ b, B (l ++ [b]) ≤ 1 := fun b => by
        have hz : (ST (l ++ [b])).Lr a = 0 := by rw [st_Lr, ← hL, zero_mul]
        simp only [hBd, if_pos hz]
        split_ifs <;> norm_num
      rw [h2]
      have ha := mul_le_mul_of_nonneg_left (h1 true) t0
      have hb := mul_le_mul_of_nonneg_left (h1 false) t1
      linarith
    have h2 : B l = φ l := by
      simp only [hBd, if_neg hEl, if_neg (not_lt.2 hfar), if_neg hx, if_neg hL.ne']
    set r : ℤ := ((ST l).j:ℤ) - a with hr
    set t := θ (((ST l).j:ℤ) - m) with ht
    have htr : t ≤ θ (ρ r) := htruth _ hfar
    have hqr : θ (ρ r) ≤ θ r := hθm (hρ r)
    have hb : ∀ b, 0 < lik θ (ρ r) b → 0 < lik θ r b →
        B (l ++ [b]) ≤ φ l * Real.exp (info θ ρ r)
          * Real.sqrt (lik θ r b / lik θ (ρ r) b) := by
      intro b h3 h4
      have eL := st_Lr θ κ ρ S M k p l b a
      have ea := st_acc θ κ ρ S M k p l b a
      rw [← hr] at eL ea
      have hL' : 0 < (ST (l ++ [b])).Lr a := by
        rw [eL]; exact mul_pos hL (div_pos h3 h4)
      have eφ : φ (l ++ [b]) = φ l * Real.exp (info θ ρ r)
          * Real.sqrt (lik θ r b / lik θ (ρ r) b) := by
        show Real.sqrt (1 / (p * (ST (l ++ [b])).Lr a))
          * Real.exp ((ST (l ++ [b])).acc a - need) = _
        rw [eL, ea]
        have e1 : 1 / (p * ((ST l).Lr a * (lik θ (ρ r) b / lik θ r b)))
            = 1 / (p * (ST l).Lr a) * (lik θ r b / lik θ (ρ r) b) := by
          field_simp
        have e2 : (ST l).acc a + info θ ρ r - need = ((ST l).acc a - need) + info θ ρ r := by ring
        rw [e1, e2, Real.sqrt_mul (one_div_nonneg.2 (mul_nonneg hp.le hL.le)), Real.exp_add]
        simp only [φ]; ring
      rw [← eφ]
      simp only [hBd, if_neg hL'.ne']
      split_ifs with h5 h6 h7
      · rcases (hEapp l b).1 h5 with h | h
        · exact absurd h hEl
        · exact h1φ _ h.2.1 h.2.2 hL'
      · exact hφ0 _
      · exact hφ0 _
      · exact le_rfl
    have hf1 : 0 < lik θ (ρ r) false := by
      show 0 < 1 - θ (ρ r); linarith [hθ1 (ρ r)]
    have hf2 : 0 < lik θ r false := by show 0 < 1 - θ r; linarith [hθ1 r]
    have hF := hb false hf1 hf2
    have hbc := bc_pos θ ρ hθ1 r
    have hexp : Real.exp (info θ ρ r) * bc θ ρ r = 1 := by
      unfold info; rw [Real.exp_neg, Real.exp_log hbc, inv_mul_cancel₀ hbc.ne']
    have key : t * Real.sqrt (θ r / θ (ρ r))
        + (1 - t) * Real.sqrt ((1 - θ r) / (1 - θ (ρ r))) ≤ bc θ ρ r
        → t * B (l ++ [true]) ≤ t * (φ l * Real.exp (info θ ρ r)
            * Real.sqrt (θ r / θ (ρ r)))
        → t * B (l ++ [true]) + (1 - t) * B (l ++ [false]) ≤ φ l := by
      intro h1 h2
      have h3 := mul_le_mul_of_nonneg_left hF t1
      simp only [lik, Bool.false_eq_true, if_false] at h3
      have h4 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (hφ0 l) (Real.exp_pos (info θ ρ r)).le)
      have h5 : φ l * Real.exp (info θ ρ r) * bc θ ρ r = φ l := by
        rw [mul_assoc, hexp, mul_one]
      nlinarith
    rw [h2]
    rcases t0.lt_or_eq with h | h
    · have hq0 : 0 < θ (ρ r) := lt_of_lt_of_le h htr
      have ht' : 0 < lik θ (ρ r) true := hq0
      have ht'' : 0 < lik θ r true := lt_of_lt_of_le hq0 hqr
      refine key (sqrt_step hq0 hqr (hθ1 r) htr) (mul_le_mul_of_nonneg_left ?_ t0)
      exact hb true ht' ht''
    · refine key ?_ (by rw [← h]; simp)
      rw [← h, zero_mul, zero_add, sub_zero, one_mul]
      have h1 : (1 - θ (ρ r)) * Real.sqrt ((1 - θ r) / (1 - θ (ρ r)))
          = Real.sqrt ((1 - θ r) * (1 - θ (ρ r))) := by
        have h0 : 0 < 1 - θ (ρ r) := hf1
        have : (1 - θ r) * (1 - θ (ρ r))
            = (1 - θ (ρ r)) ^ 2 * ((1 - θ r) / (1 - θ (ρ r))) := by field_simp
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le]
      unfold bc
      rcases (hθ0 (ρ r)).lt_or_eq with h0 | h0
      · have := sqrt_step h0 hqr (hθ1 r) h0.le
        rwa [zero_mul, zero_add, sub_zero, one_mul] at this
      · rw [← h0]; simp
  refine (Ex_super θ κ ρ S M k p m hθ0 hθ1 B _ hB N [] (fun o _ => ?_)).trans ?_
  · simp only [hBd]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact hφ0 o
  · have h0 : φ [] = Real.sqrt (1 / p) * Real.exp (- need) := by
      show Real.sqrt (1 / (p * 1)) * Real.exp (0 - need) = _
      rw [mul_one, zero_sub]
    simp only [hBd]
    rw [if_neg (show ¬ jm < (ST []).j from Nat.not_lt_zero _),
      if_neg (show ¬ (ST []).x a from id),
      if_neg (show (ST []).Lr a ≠ 0 from one_ne_zero), ← h0]
    split_ifs with h
    · obtain ⟨n, hn, -, -, h2⟩ := h
      have : ([] : List Bool).take n = [] := by simp
      rw [this] at h2
      exact h1φ [] id h2 (show (0:ℝ) < 1 from one_pos)
    · exact le_rfl

/-! ### Information collected, bad levels, completion -/

lemma acc_ge (hκ : Monotone κ) (hk : 1 ≤ k) (a : ℕ) (l : List Bool) :
    ∑ j ∈ range (ST l).j, (dw θ κ ρ S M k p l j : ℝ) * info θ ρ ((j:ℤ) - a)
      + (ST l).c * info θ ρ (((ST l).j:ℤ) - a) ≤ (ST l).acc a := by
  induction l using List.reverseRecOn with
  | nil =>
    show ∑ j ∈ range 0, _ + ((0:ℕ):ℝ) * _ ≤ (0:ℝ)
    simp
  | append_singleton l b ih =>
    have I := inv θ κ ρ S M k p hκ hk l
    have hcur : dw θ κ ρ S M k p (l ++ [b]) (ST l).j = (ST l).c + 1 := by
      rw [dw_append, if_pos rfl, I.cur]
    have hsum : ∑ j ∈ range (ST l).j,
          (dw θ κ ρ S M k p (l ++ [b]) j : ℝ) * info θ ρ ((j:ℤ) - a)
        = ∑ j ∈ range (ST l).j, (dw θ κ ρ S M k p l j : ℝ) * info θ ρ ((j:ℤ) - a) :=
      sum_congr rfl (fun j hj => by
        rw [dw_append, if_neg (ne_of_gt (mem_range.1 hj)), add_zero])
    rw [st_acc]
    rcases st_step θ κ ρ S M k p l b with ⟨-, hj, hc⟩ | ⟨-, hj, hc⟩
    · rw [hj, hc, sum_range_succ, hsum, hcur]
      push_cast
      linarith
    · rw [hj, hc, hsum]
      push_cast
      linarith

/-- On reaching level `j`, type `a ≤ j` has collected at least `k J(j-a)`. -/
lemma acc_level (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hκ : Monotone κ) (hk : 1 ≤ k)
    (a j : ℕ) (haj : a ≤ j) (l : List Bool) (hl : (ST l).j = j) :
    (k:ℝ) * J θ ρ (j - a) ≤ (ST l).acc a := by
  have I := inv θ κ ρ S M k p hκ hk l
  have hi := info_nonneg θ ρ hθ0 hθ1
  refine le_trans ?_ (acc_ge θ κ ρ S M k p hκ hk a l)
  rw [hl]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hi _)))
  have h1 : ∑ x ∈ range j, (k:ℝ) * info θ ρ ((x:ℤ) - a)
      ≤ ∑ x ∈ range j, (dw θ κ ρ S M k p l x : ℝ) * info θ ρ ((x:ℤ) - a) := by
    refine sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right ?_ (hi _))
    obtain ⟨n, -, -, -, h3⟩ := I.past x (by rw [hl]; exact mem_range.1 hx)
    exact_mod_cast le_trans (le_max_left _ _) h3
  refine le_trans ?_ h1
  have e : j = a + (j - a) := by omega
  conv_rhs => rw [e, sum_range_add]
  have h2 : ∑ x ∈ range (j - a), (k:ℝ) * info θ ρ (((a + x : ℕ):ℤ) - a)
      = (k:ℝ) * J θ ρ (j - a) := by
    unfold J; rw [mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    congr 2; push_cast; ring
  rw [h2]
  exact le_add_of_nonneg_left (sum_nonneg (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hi _)))

/-- The controller is at level `j` at a time when its least unexcluded type is `≤ j - s1`. -/
def BadLev (s1 j : ℕ) (o : List Bool) : Prop :=
  ∃ n ≤ o.length, (ST (o.take n)).j = j ∧ mhat M (ST (o.take n)).x + s1 ≤ j

open Classical in
noncomputable def nbad (s1 m : ℕ) (o : List Bool) : ℕ :=
  ((range (m+S)).filter (fun j => BadLev θ κ ρ S M k p s1 j o)).card

open Classical in
/-- **Completion, pathwise.** -/
theorem finished_of_le (hκ : Monotone κ) (hk : 1 ≤ k) (s1 m : ℕ) (hkap : κ ((s1:ℤ) - 1) ≤ k)
    (o : List Bool)
    (h : k * (m+S) + κ ((S:ℤ) - 1) * nbad θ κ ρ S M k p s1 m o ≤ o.length) :
    m + S ≤ (ST o).j := by
  by_contra hlt
  rw [not_le] at hlt
  have I := inv θ κ ρ S M k p hκ hk o
  set K := κ ((S:ℤ) - 1) with hK
  have hb : ∀ j n, n ≤ o.length → (ST (o.take n)).j = j →
      T (ST (o.take n)).x j ≤ k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0) := by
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
      dw θ κ ρ S M k p o j ≤ k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0) := by
    intro j hj
    obtain ⟨n, hn, h1, h2, -⟩ := I.past j (mem_range.1 hj)
    exact h1.trans (hb j n hn.le h2)
  have hcur : (ST o).c < k + K *
      (if BadLev θ κ ρ S M k p s1 (ST o).j o then 1 else 0) := by
    refine lt_of_lt_of_le I.lt ?_
    have := hb (ST o).j o.length le_rfl (by rw [List.take_length])
    rwa [List.take_length] at this
  have h1 : o.length < ∑ j ∈ range ((ST o).j + 1),
      (k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0)) := by
    rw [sum_range_succ]
    have := sum_le_sum hpast
    have := I.len
    omega
  have h2 : ∑ j ∈ range ((ST o).j + 1),
        (k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0))
      ≤ ∑ j ∈ range (m+S), (k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0)) :=
    sum_le_sum_of_subset (range_mono hlt)
  have h3 : ∑ j ∈ range (m+S), (k + K * (if BadLev θ κ ρ S M k p s1 j o then 1 else 0))
      = k * (m+S) + K * nbad θ κ ρ S M k p s1 m o := by
    unfold nbad
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum, card_filter, mul_comm k]
  omega

/-! ### Expectations -/

lemma Ex_one (m n : ℕ) (c : ℝ) : ∀ l, Ex LEV θ () m n l (fun _ => c) = c := by
  induction n with
  | zero => intro l; rfl
  | succ n ih => intro l; show _ * Ex _ _ _ _ _ _ _ + _ * Ex _ _ _ _ _ _ _ = _; rw [ih, ih]; ring

lemma Ex_sum {ι : Type*} (s : Finset ι) (m n : ℕ) (f : ι → List Bool → ℝ) :
    ∀ l, Ex LEV θ () m n l (fun o => ∑ i ∈ s, f i o) = ∑ i ∈ s, Ex LEV θ () m n l (f i) := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    show _ * Ex _ _ _ _ _ _ _ + _ * Ex _ _ _ _ _ _ _ = ∑ i ∈ s, (_ * _ + _ * _)
    rw [ih, ih, sum_add_distrib, mul_sum, mul_sum]

lemma Pr_eq (m N : ℕ) (A : Unit → List Bool → Prop) [∀ o, Decidable (A () o)] :
    Pr (fun _ => 1) LEV θ N m A = Ex LEV θ () m N [] (fun o => if A () o then 1 else 0) := by
  unfold Pr Exp
  rw [Fintype.sum_unique, one_mul]
  congr 1
  funext o
  change (@ite ℝ (A () o) (Classical.propDecidable _) 1 0) = _
  split_ifs <;> rfl

local notation "STc" Δ:max s1:max => st θ κ (capRef Δ s1) S M k p
local notation "LEVc" Δ:max s1:max => lev θ κ (capRef Δ s1) S M k p

/-- **Liveness.**  Truth `m ≥ a + Δ`, controller at level `j ≤ m + s1 - Δ`. -/
theorem liveness (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (s1 Δ m a j N : ℕ) (ham : a + Δ ≤ m)
    (haj : a ≤ j) (hj : j + Δ ≤ m + s1) :
    Pr (fun _ => 1) (LEVc Δ s1) θ N m
        (fun _ o => ∃ n ≤ o.length, ((STc Δ s1) (o.take n)).j = j ∧ ¬ ((STc Δ s1) (o.take n)).x a)
      ≤ Real.sqrt (1 / p) * Real.exp (-((k:ℝ) * J θ (capRef Δ s1) (j - a))) := by
  classical
  rw [Pr_eq]
  refine le_trans (Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ _ N [] (fun o _ => ?_))
    (live_prob θ κ (capRef Δ s1) S M k p hθ0 hθ1 hθm hp hp1
      (fun r => by unfold capRef; omega) m a N j (fun j' hj' => hθm (by unfold capRef; omega)) _)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · obtain ⟨n, hn, hj', hx⟩ := h1
    exact absurd ⟨n, hn, hj'.le, hx,
      acc_level θ κ (capRef Δ s1) S M k p hθ0 hθ1 hκ hk a j haj _ hj'⟩ h2
  · exact zero_le_one
  · exact le_rfl

/-- Probability of a bad level well below the truth. -/
theorem bad_prob (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (Δ m j N s1 : ℕ) (hm : m ≤ M)
    (hj : j + Δ < m + s1) (c ι : ℝ) (hι : 0 < ι) (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ k * J θ (capRef Δ s1) s1) :
    Pr (fun _ => 1) (LEVc Δ s1) θ N m (fun _ o => BadLev θ κ (capRef Δ s1) S M k p s1 j o)
      ≤ Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))) := by
  classical
  set L := Real.log (1/p) with hL
  set q := Real.exp (-(k * ι)) with hq
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by have := mul_pos hk0 hι; linarith)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  set A := range (j + 1 - s1) with hA
  have hmem : ∀ a ∈ A, a + s1 ≤ j := fun a ha => by
    rw [hA, mem_range] at ha; omega
  have h1 : Pr (fun _ => 1) (LEVc Δ s1) θ N m (fun _ o => BadLev θ κ (capRef Δ s1) S M k p s1 j o)
      ≤ ∑ a ∈ A, Pr (fun _ => 1) (LEVc Δ s1) θ N m
          (fun _ o => ∃ n ≤ o.length, ((STc Δ s1) (o.take n)).j = j ∧ ¬ ((STc Δ s1) (o.take n)).x a) := by
    simp only [Pr_eq]
    rw [← Ex_sum]
    refine Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ _ N [] (fun o _ => ?_)
    have hnn : ∀ a ∈ A, (0:ℝ) ≤ if (∃ n ≤ o.length, ((STc Δ s1) (o.take n)).j = j ∧
        ¬ ((STc Δ s1) (o.take n)).x a) then 1 else 0 := fun a _ => by split_ifs <;> norm_num
    split_ifs with h
    swap
    · exact sum_nonneg hnn
    obtain ⟨n, hn, hjn, hmh⟩ := h
    set a := mhat M ((STc Δ s1) (o.take n)).x with ha
    have haA : a ∈ A := by rw [hA, mem_range]; omega
    have ham : a < M := by omega
    have hx : ¬ ((STc Δ s1) (o.take n)).x a := by
      have hspec : ¬ ((STc Δ s1) (o.take n)).x a ∨ a = M := by
        classical
        rw [ha]
        exact Nat.find_spec (p := fun b => ¬ ((STc Δ s1) (o.take n)).x b ∨ b = M) ⟨M, Or.inr rfl⟩
      exact hspec.resolve_right (ne_of_lt ham)
    refine le_trans ?_ (single_le_sum hnn haA)
    rw [if_pos ⟨n, hn, hjn, hx⟩]
  have hsq : Real.sqrt (1/p) * Real.exp (-((k:ℝ) * J θ (capRef Δ s1) s1)) ≤ Real.exp (-(c * L)) := by
    have hs : Real.sqrt (1/p) = Real.exp (L/2) := by
      rw [Real.exp_half, hL, Real.exp_log (one_div_pos.2 hp)]
    rw [hs, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have h2 : ∀ a ∈ A, Pr (fun _ => 1) (LEVc Δ s1) θ N m
        (fun _ o => ∃ n ≤ o.length, ((STc Δ s1) (o.take n)).j = j ∧ ¬ ((STc Δ s1) (o.take n)).x a)
      ≤ Real.exp (-(c * L)) * q ^ (j - s1 - a) := by
    intro a ha
    have h3 := hmem a ha
    refine (liveness θ κ S M k p hθ0 hθ1 hθm hκ hk hp hp1 s1 Δ m a j N (by omega) (by omega)
      (by omega)).trans ?_
    have hJt : J θ (capRef Δ s1) s1 + (j - s1 - a : ℕ) * ι ≤ J θ (capRef Δ s1) (j - a) := by
      have e : j - a = s1 + (j - s1 - a) := by omega
      unfold J
      rw [e, sum_range_add]
      refine add_le_add le_rfl ?_
      have := card_nsmul_le_sum (range (j - s1 - a))
        (fun x => info θ (capRef Δ s1) ((s1 + x : ℕ):ℤ)) ι
        (fun x _ => hinfo.trans (info_cap_mono θ Δ s1 hθ0 hθ1 hθm _ (Nat.le_add_right _ _)))
      rwa [card_range, nsmul_eq_mul] at this
    have h4 := mul_le_mul_of_nonneg_left hJt hk0.le
    have h5 : Real.exp (-((k:ℝ) * J θ (capRef Δ s1) (j - a)))
        ≤ Real.exp (-((k:ℝ) * J θ (capRef Δ s1) s1)) * q ^ (j - s1 - a) := by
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

/-- **Expected number of bad levels.** -/
theorem expected_bad_le (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1 : s1 ≤ S) (c ι : ℝ) (hι : 0 < ι) (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ k * J θ (capRef Δ s1) s1) :
    Ex (LEVc Δ s1) θ () m N [] (fun o => (nbad θ κ (capRef Δ s1) S M k p s1 m o : ℝ))
      ≤ ((S + Δ - s1 : ℕ) : ℝ) + ((m + s1 - Δ : ℕ) : ℝ)
          * (Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι)))) := by
  classical
  set ε := Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))) with hε
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    have := mul_pos hk0 hι; linarith
  have e : (fun o => (nbad θ κ (capRef Δ s1) S M k p s1 m o : ℝ))
      = fun o => ∑ j ∈ range (m+S), if BadLev θ κ (capRef Δ s1) S M k p s1 j o then (1:ℝ) else 0 := by
    funext o; unfold nbad; rw [sum_boole]
  rw [e, Ex_sum]
  set j0 := m + s1 - Δ with hj0
  have h1 : ∀ j ∈ range (m+S), Ex (LEVc Δ s1) θ () m N []
        (fun o => if BadLev θ κ (capRef Δ s1) S M k p s1 j o then (1:ℝ) else 0)
      ≤ (if j < j0 then ε else 1) := by
    intro j _
    split_ifs with h
    · have := bad_prob θ κ S M k p hθ0 hθ1 hθm hκ hk hp hp1 Δ m j N s1 hm (by omega)
        c ι hι hinfo hJ
      rwa [Pr_eq] at this
    · refine le_trans (Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ (fun _ => 1) N [] (fun o _ => ?_))
        (le_of_eq (Ex_one θ κ (capRef Δ s1) S M k p m N 1 []))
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

/-- **High-probability completion** (Markov). -/
theorem not_finished_le (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ k) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1 : s1 ≤ S) (hkap : κ ((s1:ℤ) - 1) ≤ k) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ k * J θ (capRef Δ s1) s1) (hN : k * (m+S) < N) :
    Pr (fun _ => 1) (LEVc Δ s1) θ N m (fun ω o => final (LEVc Δ s1) N ω o < m + S)
      ≤ (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) * (((S + Δ - s1 : ℕ) : ℝ)
          + ((m + s1 - Δ : ℕ) : ℝ)
          * (Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(k * ι))))) := by
  classical
  have hD : (0:ℝ) < (N:ℝ) - k * (m+S) := by
    have : ((k * (m+S) : ℕ) : ℝ) < (N:ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  set C := (κ ((S:ℤ) - 1) : ℝ) / ((N:ℝ) - k * (m+S)) with hC
  have hC0 : 0 ≤ C := div_nonneg (Nat.cast_nonneg _) hD.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (expected_bad_le θ κ S M k p hθ0 hθ1 hθm hκ hk hp hp1 Δ m N s1 hm hs1 c ι hι hinfo hJ) hC0)
  have hlin : Ex (LEVc Δ s1) θ () m N [] (fun o => C * (nbad θ κ (capRef Δ s1) S M k p s1 m o : ℝ))
      = C * Ex (LEVc Δ s1) θ () m N [] (fun o => (nbad θ κ (capRef Δ s1) S M k p s1 m o : ℝ)) :=
    DiscreteLowerBound.Ex_mul (LEVc Δ s1) θ () m N [] C _
  rw [← hlin, Pr_eq]
  refine Ex_le θ κ (capRef Δ s1) S M k p m hθ0 hθ1 _ _ N [] (fun o ho => ?_)
  have hoN : o.length = N := by simpa using ho
  split_ifs with h
  swap
  · exact mul_nonneg hC0 (Nat.cast_nonneg _)
  rw [final_eq θ κ (capRef Δ s1) S M k p N o hoN] at h
  have h1 : N < k * (m+S) + κ ((S:ℤ) - 1) * nbad θ κ (capRef Δ s1) S M k p s1 m o := by
    by_contra h2
    have := finished_of_le θ κ (capRef Δ s1) S M k p hκ hk s1 m hkap o (by omega)
    omega
  have h2 : (N:ℝ) < k * (m+S) + κ ((S:ℤ) - 1) * nbad θ κ (capRef Δ s1) S M k p s1 m o := by
    exact_mod_cast h1
  rw [hC, div_mul_eq_mul_div, le_div_iff₀ hD, one_mul]
  linarith

/-- **Non-vacuity.**  A two-valued sensor satisfies every hypothesis of `expected_bad_le`. -/
theorem nonvacuous (m M N : ℕ) (hm : m ≤ M) :
    ∃ θ : ℤ → ℝ, (∀ r, 0 ≤ θ r) ∧ (∀ r, θ r < 1) ∧ Monotone θ ∧
      Ex (lev θ (fun _ => 1) (capRef 2 1) 1 M 2 (1/2)) θ () m N []
          (fun o => (nbad θ (fun _ => 1) (capRef 2 1) 1 M 2 (1/2) 1 m o : ℝ))
        ≤ ((1 + 2 - 1 : ℕ) : ℝ) + ((m + 1 - 2 : ℕ) : ℝ)
            * (Real.exp (-((1/2) * Real.log (1/(1/2))))
              / (1 - Real.exp (-(((2:ℕ):ℝ) * (Real.log 2 / 2))))) := by
  set θ : ℤ → ℝ := fun r => if r < 0 then 0 else 1/2 with hθ
  have h0 : ∀ r, 0 ≤ θ r := fun r => by simp only [hθ]; split_ifs <;> norm_num
  have h1 : ∀ r, θ r < 1 := fun r => by simp only [hθ]; split_ifs <;> norm_num
  have hmono : Monotone θ := fun a b hab => by
    simp only [hθ]; split_ifs <;> first | omega | norm_num
  have hinfo : ∀ t : ℤ, 0 ≤ t → t ≤ 1 → info θ (capRef 2 1) t = Real.log 2 / 2 := by
    intro t ht ht1
    have hb : bc θ (capRef 2 1) t = Real.sqrt (1/2) := by
      have e1 : θ (capRef 2 1 t) = 0 := by
        simp only [hθ]; rw [if_pos]; unfold capRef; push_cast; omega
      have e2 : θ t = 1/2 := by simp only [hθ]; rw [if_neg (not_lt.2 ht)]
      unfold bc; rw [e1, e2]; norm_num
    unfold info
    rw [hb, Real.log_sqrt (by norm_num), one_div, Real.log_inv]; ring
  have hJ1 : J θ (capRef 2 1) 1 = Real.log 2 / 2 := by
    unfold J; rw [sum_range_one]; exact hinfo _ le_rfl (by norm_num)
  refine ⟨θ, h0, h1, hmono, ?_⟩
  refine expected_bad_le θ (fun _ => 1) 1 M 2 (1/2) h0 h1 hmono monotone_const (by norm_num)
    (by norm_num) (by norm_num) 2 m N 1 hm le_rfl (1/2) (Real.log 2 / 2)
    (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith)
    (ge_of_eq (hinfo _ (by norm_num) (by norm_num))) ?_
  rw [hJ1]; norm_num
  linarith

end CountingController
