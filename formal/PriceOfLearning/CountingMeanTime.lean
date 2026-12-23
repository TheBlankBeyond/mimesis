import PriceOfLearning.CountingAllSizes

/-!
# Expected completion time, Bernoulli sensor

An upper bound on the truncated expected completion time of one controller, uniformly in the horizon.
-/

open Finset Real
open DiscreteLowerBound (Ex Pr Exp Violated dwell final cdwell info1)
open CountingController CountingSharpPrice CountingAllSizes

namespace CountingMeanTime

section Bound

variable (θ : ℤ → ℝ) (κ : ℤ → ℕ) (S M kp : ℕ) (p : ℝ)

local notation "STc" Δ:max s1:max => st θ κ (capRef Δ s1) S M kp p
local notation "LEVc" Δ:max s1:max => lev θ κ (capRef Δ s1) S M kp p
local notation "DWc" Δ:max s1:max => dw θ κ (capRef Δ s1) S M kp p

/-- Expected number of levels held longer than the pace (the bound inside `not_finished_long`). -/
theorem expected_long_le (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
    (hκ : Monotone κ) (hk : 1 ≤ kp) (hp : 0 < p) (hp1 : p < 1) (Δ m N s1 : ℕ) (hm : m ≤ M)
    (hs1 : s1 ≤ S) (hkap : κ ((s1:ℤ) - 1) ≤ kp) (c ι : ℝ) (hι : 0 < ι)
    (hinfo : ι ≤ info θ (capRef Δ s1) s1)
    (hJ : (1/2 + c) * Real.log (1/p) ≤ kp * J θ (capRef Δ s1) (s1+1)) :
    Ex (LEVc Δ s1) θ () m N []
        (fun o => (((range (m+S)).filter (fun j => kp < (DWc Δ s1) o j)).card : ℝ))
      ≤ ((S + Δ - s1 : ℕ) : ℝ) + ((m + s1 - Δ : ℕ) : ℝ)
          * (Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(kp * ι)))) := by
  classical
  set ε := Real.exp (-(c * Real.log (1/p))) / (1 - Real.exp (-(kp * ι))) with hε
  have hk0 : (0:ℝ) < kp := by exact_mod_cast hk
  have hε0 : 0 ≤ ε := by
    refine div_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    have := mul_pos hk0 hι; linarith
  have e : (fun o => (((range (m+S)).filter (fun j => kp < (DWc Δ s1) o j)).card : ℝ))
      = fun o => ∑ j ∈ range (m+S), if kp < (DWc Δ s1) o j then (1:ℝ) else 0 := by
    funext o; rw [sum_boole]
  rw [e, Ex_sum]
  set j0 := m + s1 - Δ with hj0
  have h1 : ∀ j ∈ range (m+S), Ex (LEVc Δ s1) θ () m N []
        (fun o => if kp < (DWc Δ s1) o j then (1:ℝ) else 0) ≤ (if j < j0 then ε else 1) := by
    intro j _
    split_ifs with h
    · exact long_prob θ κ S M kp p hθ0 hθ1 hθm hκ hk hp hp1 Δ m j N s1 hm (by omega) hkap
        c ι hι hinfo hJ
    · refine le_trans (Ex_le θ κ (capRef Δ s1) S M kp p m hθ0 hθ1 _ (fun _ => 1) N []
        (fun o _ => ?_)) (le_of_eq (Ex_one θ κ (capRef Δ s1) S M kp p m N 1 []))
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

variable (ρ : ℤ → ℤ)

lemma dw_take_le (o : List Bool) {t : ℕ} (ht : t ≤ o.length) (j : ℕ) :
    dw θ κ ρ S M kp p (o.take t) j ≤ dw θ κ ρ S M kp p o j := by
  unfold dw cdwell
  rw [List.length_take, min_eq_left ht]
  refine card_le_card (fun i hi => ?_)
  rw [mem_filter, mem_range] at hi ⊢
  refine ⟨lt_of_lt_of_le hi.1 ht, ?_⟩
  have := hi.2
  dsimp only at this ⊢
  rwa [List.take_take, min_eq_left hi.1.le] at this

/-- Pathwise bound on the truncated completion time. -/
theorem time_le (hκ : Monotone κ) (hk : 1 ≤ kp) (m : ℕ) (o : List Bool) :
    ((range o.length).filter (fun t => (st θ κ ρ S M kp p (o.take t)).j < m+S)).card
      ≤ kp * (m+S) + κ ((S:ℤ) - 1)
          * ((range (m+S)).filter (fun j => kp < dw θ κ ρ S M kp p o j)).card + 1 := by
  refine le_trans (card_le_card (fun t ht => ?_)) (card_range _).le
  rw [mem_filter, mem_range] at ht
  rw [mem_range]
  by_contra hc
  have hlen : (o.take t).length = t := by rw [List.length_take, min_eq_left ht.1.le]
  have hsub : (range (m+S)).filter (fun j => kp < dw θ κ ρ S M kp p (o.take t) j)
      ⊆ (range (m+S)).filter (fun j => kp < dw θ κ ρ S M kp p o j) := fun j hj => by
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_lt_of_le hj.2 (dw_take_le θ κ S M kp p ρ o ht.1.le j)⟩
  have h1 := Nat.mul_le_mul_left (κ ((S:ℤ) - 1)) (card_le_card hsub)
  have := finished_long θ κ ρ S M kp p hκ hk m (o.take t) (by rw [hlen]; omega)
  omega

end Bound

/-- Truncated completion time `min(T,N)` of the path `o` (of length `N`). -/
noncomputable def ctime (lv : Unit → List Bool → ℕ) (n : ℕ) (o : List Bool) : ℝ :=
  (((range o.length).filter (fun t => lv () (o.take t) < n)).card : ℝ)

lemma ctime_congr (lv lv' : Unit → List Bool → ℕ) (n : ℕ) (o : List Bool)
    (h : ∀ t < o.length, lv () (o.take t) = lv' () (o.take t)) : ctime lv n o = ctime lv' n o := by
  unfold ctime
  rw [filter_congr (q := fun t => lv' () (o.take t) < n) (fun t ht => by rw [h t (mem_range.1 ht)])]

section Main

variable (θ : ℤ → ℝ) (k : ℤ → ℝ) (S : ℕ) (hS : 0 < S)
variable (hθ0 : ∀ r, 0 ≤ θ r) (hθ1 : ∀ r, θ r < 1) (hθm : Monotone θ)
variable (hθz : ∀ r < 0, θ r = 0) (hkm : Monotone k) (hkz : ∀ r < 0, k r = 0)
include hθ0 hθ1 hθm hθz hkm hkz

set_option maxHeartbeats 2000000 in
/-- **Expected completion time, one controller for every size.** -/
theorem mean_all_sizes (δ : ℝ) (hδ : 0 < δ) :
    ∃ (L0 : ℝ) (M0 : ℕ), ∀ L ≥ L0, ∃ lv : Unit → List Bool → ℕ,
      (∀ ω l t, lv ω l ≤ lv ω (l ++ t)) ∧ ∀ m N : ℕ,
        Pr (fun _ => 1) lv θ N m (Violated lv N (demand k L) S m) ≤ Real.exp (-L)
        ∧ Exp (fun _ => 1) lv θ N m (fun _ o => ctime lv (m+S) o)
          ≤ (kstar θ k S hS + δ) * L * ((m + M0 : ℕ) : ℝ) := by
  obtain ⟨q, hq, hq1⟩ : ∃ q : ℝ, 0 < q ∧ q = 1 := ⟨1, one_pos, rfl⟩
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
  set target := δ / (16 * (kS + 1)) with htg
  have htg0 : 0 < target := by rw [htg]; positivity
  set X := target * (1 - Real.exp (-ι)) with hX
  set B := (a+1) * S + (kS+1) * (S+1) + 1 with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨max (max 1 (4/δ)) (if kS < a then 1 else -Real.log X / c), ⌈B/δ⌉₊, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL4 : 4/δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL0 : 0 < L := by linarith
  set M0 := ⌈B/δ⌉₊ with hM0
  set kp := ⌈L * a⌉₊ with hkp
  have hkp1 : 1 ≤ kp := Nat.one_le_iff_ne_zero.2 (by
    rw [hkp]; exact (Nat.ceil_pos.2 (mul_pos hL0 ha0)).ne')
  have hkpU : (kp:ℝ) ≤ L * a + 1 := (Nat.ceil_lt_add_one (mul_nonneg hL0.le ha0.le)).le
  set p := Real.exp (-L) with hp
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hLp : Real.log (1/p) = L := by
    rw [hp, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hρ : ∀ r < 0, capRef Δ s1 r < 0 := fun r hr => by unfold capRef; omega
  set κ := demand k L with hκd
  have hκ : Monotone κ := demand_mono hkm hL0.le
  set lv : Unit → List Bool → ℕ :=
    fun ω l => lev θ κ (capRef Δ s1) S (l.length+1) kp p ω l with hlv
  have agree : ∀ (M : ℕ) (l : List Bool), l.length + 1 ≤ M →
      lv () l = lev θ κ (capRef Δ s1) S M kp p () l := fun M l hl =>
    congrArg St.j (st_range θ κ (capRef Δ s1) S kp p hθz hρ hp0 hp1 _ M l le_rfl hl)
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
  refine ⟨lv, ?_, fun m N => ?_⟩
  · intro ω l t
    have h1 := agree ((l ++ t).length + 1) l (by simp)
    have h2 := agree ((l ++ t).length + 1) (l ++ t) le_rfl
    cases ω
    rw [h1, h2]
    exact lev_mono _ _ _ _ _ _ _ _ _ _
  set M := max m (N+1) with hM
  have hMN : N + 1 ≤ M := le_max_right _ _
  have hmM : m ≤ M := le_max_left _ _
  have hviol : ∀ o : List Bool, o.length = N →
      (Violated lv N κ S m () o ↔ Violated (lev θ κ (capRef Δ s1) S M kp p) N κ S m () o) := by
    intro o ho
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
    unfold DiscreteLowerBound.Violated
    rw [hf]
    simp only [hd]
  refine ⟨?_, ?_⟩
  · rw [hPr M N m _ (Violated (lev θ κ (capRef Δ s1) S M kp p) N κ S m) hMN hviol]
    exact safety θ κ (capRef Δ s1) S M kp p hθ0 hθ1 hκ hkp1 hp0 hp1 m N hmM
  -- transfer the expectation to the controller of range `M`
  have hE : Exp (fun _ => 1) lv θ N m (fun _ o => ctime lv (m+S) o)
      = Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N []
          (fun o => ctime (lev θ κ (capRef Δ s1) S M kp p) (m+S) o) := by
    unfold DiscreteLowerBound.Exp
    rw [Fintype.sum_unique, one_mul]
    refine Ex_congr θ lv (lev θ κ (capRef Δ s1) S M kp p) m (fun o => ctime lv (m+S) o)
      (fun o => ctime (lev θ κ (capRef Δ s1) S M kp p) (m+S) o) N []
      (fun l' hl' => agree M l' (by simp at hl'; omega)) (fun o ho => ?_)
    have ho' : o.length = N := by simpa using ho
    exact ctime_congr _ _ _ o (fun t ht => agree M (o.take t) (by simp; omega))
  rw [hE]
  set K : ℝ := (κ ((S:ℤ) - 1) : ℝ) with hKd
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKU : K ≤ L * (kS + 1) := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hL0.le hkS0)).le
    show (⌈L * kS⌉₊ : ℝ) ≤ _
    linarith
  -- bound on the expectation in terms of `E[#long]`
  set nl : List Bool → ℝ := fun o => (((range (m+S)).filter
      (fun j => kp < dw θ κ (capRef Δ s1) S M kp p o j)).card : ℝ) with hnl
  have hEle : Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N []
        (fun o => ctime (lev θ κ (capRef Δ s1) S M kp p) (m+S) o)
      ≤ ((kp:ℝ) * (m+S) + 1) + K * Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N [] nl := by
    have h1 : Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N []
          (fun o => ctime (lev θ κ (capRef Δ s1) S M kp p) (m+S) o)
        ≤ Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N []
          (fun o => ∑ i : Fin 2, if i = 0 then (kp:ℝ) * (m+S) + 1 else K * nl o) := by
      refine Ex_le θ κ (capRef Δ s1) S M kp p m hθ0 hθ1 _ _ N [] (fun o _ => ?_)
      have h := time_le θ κ S M kp p (capRef Δ s1) hκ hkp1 m o
      rw [Fin.sum_univ_two, if_pos rfl, if_neg one_ne_zero]
      have h' : ctime (lev θ κ (capRef Δ s1) S M kp p) (m+S) o
          ≤ (kp:ℝ) * (m+S) + K * nl o + 1 := by
        have h2 := (Nat.cast_le (α := ℝ)).2 h
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h2
        exact h2
      linarith
    rw [Ex_sum, Fin.sum_univ_two] at h1
    simp only [ite_true, one_ne_zero, ite_false] at h1
    have e1 := Ex_one θ κ (capRef Δ s1) S M kp p m N ((kp:ℝ) * (m+S) + 1) []
    have e2 := DiscreteLowerBound.Ex_mul (lev θ κ (capRef Δ s1) S M kp p) θ () m N [] K nl
    rwa [e1, e2] at h1
  refine hEle.trans ?_
  -- bound on `E[#long]`
  have hlong : K * Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N [] nl
      ≤ L * (kS+1) * (S+1) + L * δ * m / 16 := by
    by_cases hcase : kS < a
    · have hKk : κ ((S:ℤ) - 1) ≤ kp :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_left (by rw [← hkS]; exact hcase.le) hL0.le)
      have h0 : Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N [] nl ≤ 0 := by
        refine (Ex_le θ κ (capRef Δ s1) S M kp p m hθ0 hθ1 nl (fun _ => 0) N []
          (fun o _ => ?_)).trans (le_of_eq (Ex_one _ _ _ _ _ _ _ m N 0 []))
        have : (range (m+S)).filter (fun j => kp < dw θ κ (capRef Δ s1) S M kp p o j) = ∅ := by
          refine filter_eq_empty_iff.2 (fun j _ hj => ?_)
          obtain ⟨n, -, h1, h2⟩ := long_visit θ κ (capRef Δ s1) S M kp p hκ hkp1 j o hj
          have I := inv θ κ (capRef Δ s1) S M kp p hκ hkp1 (o.take n)
          have h3 := I.lt
          have h4 : tau κ S M kp (st θ κ (capRef Δ s1) S M kp p (o.take n)).x
              (st θ κ (capRef Δ s1) S M kp p (o.take n)).j ≤ kp :=
            max_le le_rfl (le_trans (hκ (min_le_right _ _)) hKk)
          omega
        simp [hnl, this]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos hK0 h0) (by positivity)
    · obtain ⟨h1, h2⟩ := hs1 hcase
      obtain ⟨hc0, hι0⟩ := hmain hcase
      have hL2 : -Real.log X / c ≤ L := by
        have := le_trans (le_max_right _ _) hL
        rwa [if_neg hcase] at this
      have hkap : κ ((s1:ℤ) - 1) ≤ kp :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_left h1.le hL0.le)
      have hJc : (1/2 + c) * Real.log (1/p) ≤ kp * J θ (capRef Δ s1) (s1+1) := by
        rw [hLp, hJ, hc]
        have hJ0 := Jc_nonneg θ hθ0 hθ1 s1
        have := mul_le_mul_of_nonneg_right (Nat.le_ceil (L * a)) (div_nonneg hJ0 zero_le_two)
        rw [← hkp] at this
        nlinarith
      have hb := expected_long_le θ κ S M kp p hθ0 hθ1 hθm hκ hkp1 hp0 hp1 Δ m N s1 hmM
        hs1S.le hkap c ι hι0 le_rfl hJc
      rw [hLp] at hb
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
      have hcount2 : ((m + s1 - Δ : ℕ) : ℝ) ≤ m := by
        exact_mod_cast (show m + s1 - Δ ≤ m by omega)
      have h6 : Ex (lev θ κ (capRef Δ s1) S M kp p) θ () m N [] nl ≤ (S+1) + m * target := by
        refine hb.trans ?_
        rw [hcount]
        exact add_le_add le_rfl (mul_le_mul hcount2 hε1 hε0 (Nat.cast_nonneg _))
      refine (mul_le_mul hKU h6 ?_ (by positivity)).trans (le_of_eq ?_)
      · have := Ex_le θ κ (capRef Δ s1) S M kp p m hθ0 hθ1 (fun _ => 0) nl N []
          (fun o _ => Nat.cast_nonneg _)
        rwa [Ex_one] at this
      · rw [htg]; field_simp
  -- arithmetic
  have h2 : 4 ≤ L * δ := by rwa [div_le_iff₀ hδ] at hL4
  have hBM : B ≤ δ * M0 := by
    have := Nat.le_ceil (B/δ)
    rw [← hM0, div_le_iff₀ hδ] at this
    linarith
  have h3 : (kp:ℝ) * (m+S) ≤ (L*a+1) * (m+S) :=
    mul_le_mul_of_nonneg_right hkpU (by positivity)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have e1 : (m:ℝ) ≤ L * δ * m / 4 := by
    have := mul_le_mul_of_nonneg_right h2 hm0; linarith
  have e2 : (S:ℝ) ≤ L * S := by
    have := mul_le_mul_of_nonneg_right hL1 hS0; linarith
  have e3 : L * B ≤ L * (δ * M0) := mul_le_mul_of_nonneg_left hBM hL0.le
  have e4 : 0 ≤ L * δ * m := by positivity
  have e5 : L * (ks * M0) ≥ 0 := by positivity
  have e6 : (ks + δ) * L * ((m + M0 : ℕ) : ℝ)
      = L * a * m + L * δ * m / 2 + L * (ks * M0) + L * (δ * M0) := by
    rw [ha]; push_cast; ring
  have e7 : L * B = L * a * S + L * S + L * (kS+1) * (S+1) + L := by rw [hB]; ring
  rw [e6]
  nlinarith

end Main

end CountingMeanTime
