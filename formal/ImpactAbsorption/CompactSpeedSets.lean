import ImpactAbsorption.StoredBit
import ImpactAbsorption.UnlimitedMass

/-!
# Compact arrival-speed sets, and the noisy latch (upper bound)
-/

namespace ImpactAbsorption

open Real Set Filter Topology ImpactCore

/-- If `log '' A` contains no interval longer than `l`, one memoryless law reaches every ratio above `1 + l - eps`. -/
theorem compact_speeds {M A : Set ℝ} {R eps rho l : ℝ} (hA : IsCompact A) (Ap : ∀ a ∈ A, 0 < a)
    (l0 : 0 ≤ l) (hl : ∀ x y : ℝ, Icc x y ⊆ log '' A → y - x ≤ l)
    (hM : Masses M R) (e0 : 0 < eps) (e1 : eps ≤ 1) (hr : 1 + l - eps < rho) :
    ∃ Phi : ℝ → ℝ → ℝ, Admissible Phi ∧ ∀ m ∈ M, ∀ u0 ∈ A, Serves Phi m u0 eps rho := by
  rcases A.eq_empty_or_nonempty with hne | hne
  · refine ⟨fun _ _ => 0, ⟨continuousOn_const, fun _ _ _ _ => le_rfl, fun _ _ _ =>
      ⟨0, fun _ _ => (LipschitzWith.const (0:ℝ)).lipschitzOnWith⟩⟩, fun _ _ u0 h => ?_⟩
    rw [hne] at h; exact absurd h (notMem_empty _)
  set B := log '' A with hB
  have Bc : IsCompact B := hA.image_of_continuousOn
    (continuousOn_log.mono (fun a ha => (Ap a ha).ne'))
  have Bne : B.Nonempty := hne.image _
  set e := (max 0 (1 + l - rho) + eps) / 2 with he
  have m1 : max 0 (1 + l - rho) < eps := max_lt e0 (by linarith)
  have e0' : 0 < e := by have := le_max_left (0:ℝ) (1 + l - rho); rw [he]; linarith
  have ee : e < eps := by rw [he]; linarith
  -- band length l' = l + d, with rho = 1 + l' - e
  set l' := rho - 1 + e with hl'
  have d0 : 0 < l' - l := by
    have h1 := le_max_right (0:ℝ) (1 + l - rho)
    have h2 : max 0 (1 + l - rho) < e := by rw [he]; linarith
    linarith
  set h := l + (l' - l) / 2 with hh
  have h0 : 0 < h := by rw [hh]; linarith
  -- every window of length h contains a point at distance >= 2 eta from B
  obtain ⟨lo, hlo⟩ := Bc.bddBelow
  obtain ⟨hi, hhi⟩ := Bc.bddAbove
  have win : ∀ x : ℝ, ∃ y ∈ Icc x (x + h), y ∉ B := by
    intro x
    by_contra c
    push Not at c
    have := hl x (x + h) (fun y hy => c y hy)
    rw [hh] at this; linarith
  set F : ℝ → ℝ := fun x => sSup ((fun t => Metric.infDist (x + t) B) '' Icc 0 h) with hF
  have Fc : Continuous F :=
    isCompact_Icc.continuous_sSup (f := fun x t => Metric.infDist (x + t) B)
      ((Metric.continuous_infDist_pt B).comp (continuous_fst.add continuous_snd))
  have att : ∀ x, ∃ t ∈ Icc 0 h, F x = Metric.infDist (x + t) B ∧
      ∀ t' ∈ Icc 0 h, Metric.infDist (x + t') B ≤ Metric.infDist (x + t) B := by
    intro x
    obtain ⟨t, ht, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h0.le)
      (f := fun t => Metric.infDist (x + t) B)
      ((Metric.continuous_infDist_pt B).comp (continuous_const.add continuous_id)).continuousOn
    have g : IsGreatest ((fun t => Metric.infDist (x + t) B) '' Icc 0 h)
        (Metric.infDist (x + t) B) :=
      ⟨mem_image_of_mem _ ht, by rintro _ ⟨t', ht', rfl⟩; exact mx ht'⟩
    exact ⟨t, ht, g.csSup_eq, fun t' ht' => mx ht'⟩
  have Fpos : ∀ x, 0 < F x := by
    intro x
    obtain ⟨t, _, eq, mx⟩ := att x
    obtain ⟨y, hy, yB⟩ := win x
    have p : 0 < Metric.infDist y B := (Bc.isClosed.notMem_iff_infDist_pos Bne).mp yB
    have := mx (y - x) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [add_sub_cancel] at this
    linarith
  set X0 := lo - h - 1 with hX0
  have lohi : lo ≤ hi := hhi (hlo Bne.some_mem |> fun _ => Bne.some_mem) |> fun q =>
    (hlo Bne.some_mem).trans q
  obtain ⟨xm, _, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (X0 - 2) (hi + 2 * h + 2))
    (nonempty_Icc.mpr (by rw [hX0]; linarith)) Fc.continuousOn
  set et := min (F xm / 2) (min ((l' - l) / 4) (h / 2)) with het
  have et0 : 0 < et := lt_min (by linarith [Fpos xm]) (lt_min (by linarith) (by linarith))
  have etF : 2 * et ≤ F xm := by
    have := min_le_left (F xm / 2) (min ((l' - l) / 4) (h / 2)); rw [← het] at this; linarith
  have etd : et ≤ (l' - l) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  -- the next tooth: a point of a gap, at least 2 et above y and at most h + 2 et above
  have step : ∀ y : ℝ, ∃ z : ℝ, y + 2 * et ≤ z ∧ z ≤ y + 2 * et + h ∧
      (y ∈ Icc (X0 - 2) (hi + h + 1) → 2 * et ≤ Metric.infDist z B) := by
    intro y
    obtain ⟨t, ht, eq, _⟩ := att (y + 2 * et)
    refine ⟨y + 2 * et + t, by linarith [ht.1], by linarith [ht.2], fun hy => ?_⟩
    have : F xm ≤ F (y + 2 * et) := by
      refine hmin ⟨by linarith [hy.1], ?_⟩
      have : et ≤ h / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hy.2]
    rw [← eq]; linarith
  choose nx n1 n2 n3 using step
  set y : ℕ → ℝ := fun n => Nat.rec X0 (fun _ z => nx z) n with hy
  have y0 : y 0 = X0 := rfl
  have ys : ∀ n, y (n+1) = nx (y n) := fun n => rfl
  have grow : ∀ n : ℕ, X0 + n * (2 * et) ≤ y n := by
    intro n
    induction n with
    | zero => simp [y0]
    | succ n ih =>
      have := n1 (y n)
      rw [ys]; push_cast; linarith
  have mono : Monotone y := monotone_nat_of_le_succ (fun n => by
    rw [ys]; linarith [n1 (y n)])
  have exb : ∀ b : ℝ, ∃ n, b < y n := by
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - X0) / (2 * et))
    rw [div_lt_iff₀ (by linarith)] at hn
    exact ⟨n, by linarith [grow n]⟩
  -- teeth: the gap points up to just above B
  obtain ⟨N, hN⟩ := exb hi
  classical
  have exN : ∃ n, hi < y n := ⟨N, hN⟩
  set N0 := Nat.find exN with hN0
  set S : Set ℝ := y '' {n | n ≤ N0} with hS
  have range_ok : ∀ n < N0, y n ∈ Icc (X0 - 2) (hi + h + 1) := by
    intro n hn
    have a : y n ≤ hi := not_lt.mp (Nat.find_min exN hn)
    have b : X0 ≤ y n := y0 ▸ mono (Nat.zero_le n)
    exact ⟨by linarith, by linarith⟩
  have far : ∀ n, 1 ≤ n → n ≤ N0 → 2 * et ≤ Metric.infDist (y n) B := by
    intro n h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [ys]; exact n3 _ (range_ok k (by omega))
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  set lam := exp (-l') with hlam
  have lam0 : 0 < lam := exp_pos _
  have l'0 : 0 < l' := by linarith
  have lam1 : lam ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have lw : log (1/lam) = l' := by rw [hlam, one_div, log_inv, log_exp, neg_neg]
  have rw' : rho = 1 + log (1/lam) - e := by rw [lw, hl']; ring
  set K := stiff et lam eps e rho R with hK
  have K0 : 0 < K := stiff_pos et0 lam0 e0' ee (by linarith) (by linarith)
  refine ⟨comb S et lam rho K, comb_admissible lam0 (by linarith) (by rw [lw, hl']; linarith) K0.le,
    fun m hm u0 hu => ?_⟩
  have u00 := Ap u0 hu
  set b := log u0 with hb
  have bB : b ∈ B := mem_image_of_mem _ hu
  have blo : lo ≤ b := hlo bB
  have bhi : b ≤ hi := hhi bB
  have exb' : ∃ n, b ≤ y n := by
    obtain ⟨n, hn⟩ := exb b
    exact ⟨n, hn.le⟩
  set n := Nat.find exb' with hn
  have bn : b ≤ y n := Nat.find_spec exb'
  have n1' : 1 ≤ n := by
    by_contra c
    have : n = 0 := by omega
    rw [this, y0] at bn; rw [hX0] at bn; linarith
  have nN : n ≤ N0 := Nat.find_min' exb' (bhi.trans (Nat.find_spec exN).le)
  have prev : y (n-1) < b := not_le.mp (Nat.find_min exb' (by omega))
  have short : y n - l' ≤ b := by
    have a := n2 (y (n-1))
    rw [← ys, show n - 1 + 1 = n by omega] at a
    rw [hh] at a; linarith
  have sep : ∀ i ≤ N0, i ≠ n → y i + 2 * et ≤ b ∨ y n + 2 * et ≤ y i := by
    intro i hi' ne
    rcases lt_or_gt_of_ne ne with c | c
    · left
      have c1 : y i ≤ y (n-1) := mono (show i ≤ n - 1 by omega)
      rcases Nat.eq_zero_or_pos i with z | z
      · have : et ≤ h / 2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [z, y0, hX0]; linarith
      · have d := far i z hi'
        have := d.trans (Metric.infDist_le_dist_of_mem bB)
        rw [Real.dist_eq, abs_of_nonpos (by linarith [c1.trans prev.le])] at this
        linarith
    · right
      have a : y (n+1) ≤ y i := mono (show n + 1 ≤ i by omega)
      have := n1 (y n)
      rw [← ys] at this; linarith
  set c := exp (y n) with hc
  have lc : log c = y n := log_exp _
  have cu : u0 ≤ c := by rw [← exp_log u00]; exact exp_le_exp.mpr bn
  have cl : c * lam ≤ u0 := by
    rw [hc, hlam, ← exp_add, ← exp_log u00]; exact exp_le_exp.mpr (by linarith)
  have hp : log c ∈ S := ⟨n, nN, lc.symm⟩
  have iso : ∀ j ∈ S, j ≠ log c → j + 2 * et ≤ log u0 ∨ log c + 2 * et ≤ j := by
    rintro j ⟨i, hi', rfl⟩ ne
    rw [lc] at ne ⊢
    exact sep i hi' (fun q => ne (by rw [q]))
  have := comb_serves (R := R) (m := m) (eps := eps) (e := e) (S := S) et0 lam0 lam1
    e0' ee e1 (exp_pos _ : 0 < c) hp iso cl cu (hM.one_le m hm) (hM.le_max m hm)
  rw [← rw', ← hK] at this
  exact this

/-- Lower bound uniform in the position of the interval. -/
theorem interval_lower_uniform {lam eps eta : ℝ} (lam0 : 0 < lam) (lam1 : lam < 1) (e0 : 0 < eps)
    (e1 : eps < 1) (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ b : ℝ, 0 < b → ∀ (A : Set ℝ), Icc (lam * b) b ⊆ A → ∀ Phi rho,
      Admissible Phi → (∀ m ∈ Icc 1 R, ∀ u0 ∈ A,
        (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v → Phi X (v X) ≤ rho * m * u0) ∧
        (∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0)) →
      1 + log (1/lam) - eps - eta ≤ rho := by
  obtain ⟨R0, H⟩ := unlimited_mass_lower_bound (eta := eta) lam0 lam1 e0 e1 eta0
  refine ⟨R0, fun R hR b b0 A hA Phi rho hP hs => ?_⟩
  set a := lam * b with ha
  have lab : a / b = lam := by rw [ha, mul_div_cancel_right₀ _ b0.ne']
  -- rescale speeds so that the interval becomes [a/b, 1]
  set Psi : ℝ → ℝ → ℝ := fun x u => Phi x (b * u) / b with hPsi
  have adm : Admissible Psi := by
    refine ⟨?_, fun x hx u hu => div_nonneg (hP.nonneg x hx _ (mul_pos b0 hu)) b0.le,
      fun c d c0 => ?_⟩
    · refine ContinuousOn.div_const ?_ _
      refine hP.cont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
        (fun q hq => ?_)
      exact ⟨hq.1, mul_pos b0 hq.2⟩
    · obtain ⟨K, hK⟩ := hP.lip (b * c) (b * d) (mul_pos b0 c0)
      refine ⟨K, fun x hx => LipschitzOnWith.of_dist_le_mul (fun p hp q hq => ?_)⟩
      have mp : b * p ∈ Icc (b * c) (b * d) :=
        ⟨mul_le_mul_of_nonneg_left hp.1 b0.le, mul_le_mul_of_nonneg_left hp.2 b0.le⟩
      have mq : b * q ∈ Icc (b * c) (b * d) :=
        ⟨mul_le_mul_of_nonneg_left hq.1 b0.le, mul_le_mul_of_nonneg_left hq.2 b0.le⟩
      have := (hK x hx).dist_le_mul _ mp _ mq
      rw [Real.dist_eq, Real.dist_eq] at this ⊢
      simp only [hPsi]
      rw [← sub_div, abs_div, abs_of_pos b0, div_le_iff₀ b0]
      rw [← mul_sub, abs_mul, abs_of_pos b0] at this
      linarith
  have back : ∀ m u0 X v, Motion Psi m u0 X v → Motion Phi m (b * u0) X (fun s => b * v s) := by
    intro m u0 X v mv
    refine ⟨by show b * v 0 = b * u0; rw [mv.init], fun s hs' => mul_pos b0 (mv.pos s hs'),
      fun s hs' => ?_⟩
    refine ((mv.ode s hs').const_mul b).congr_deriv ?_
    simp only [hPsi]; field_simp
  have mem : ∀ u0 ∈ Icc (a/b) 1, b * u0 ∈ A := by
    intro u0 hu
    refine hA ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hu.1 b0.le
      rwa [mul_div_cancel₀ _ b0.ne'] at this
    · simpa using mul_le_mul_of_nonneg_left hu.2 b0.le
  have hr : HasRatio (Icc 1 R) (a/b) eps Psi rho := by
    refine ⟨fun m hm u0 hu X hX v mv => ?_, fun m hm u0 hu v mv => ?_⟩
    · have := (hs m hm _ (mem u0 hu)).1 X hX _ (back _ _ _ _ mv)
      simp only [hPsi]
      rw [div_le_iff₀ b0]; linarith
    · have := (hs m hm _ (mem u0 hu)).2 _ (back _ _ _ _ mv)
      have h' : b * v 1 ≤ b * (eps * u0) := by linarith
      exact le_of_mul_le_mul_left h' b0
  rw [lab] at hr
  exact H R hR Psi rho adm hr

/-- If `A` contains `[a, b]`, then for large mass ranges every admissible law serving `A` has ratio at least
`1 + log (b/a) - eps - eta`. -/
theorem interval_lower {a b eps eta : ℝ} (a0 : 0 < a) (ab : a < b) (e0 : 0 < eps) (e1 : eps < 1)
    (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ (A : Set ℝ), Icc a b ⊆ A → ∀ Phi rho, Admissible Phi →
      (∀ m ∈ Icc 1 R, ∀ u0 ∈ A,
        (∀ X ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m u0 X v → Phi X (v X) ≤ rho * m * u0) ∧
        (∀ v, Motion Phi m u0 1 v → v 1 ≤ eps * u0)) →
      1 + log (b/a) - eps - eta ≤ rho := by
  have b0 : 0 < b := a0.trans ab
  have lam0 : 0 < a/b := div_pos a0 b0
  have lam1 : a/b < 1 := (div_lt_one b0).mpr ab
  obtain ⟨R0, H⟩ := interval_lower_uniform (eta := eta) lam0 lam1 e0 e1 eta0
  refine ⟨R0, fun R hR A hA Phi rho hP hs => ?_⟩
  have := H R hR b b0 A (by rwa [div_mul_cancel₀ _ b0.ne']) Phi rho hP hs
  rwa [one_div_div] at this

/-- Upper bound: `K ≥ 2` latch states, `log u0` read with error at most `g`, unlimited speeds; every ratio above
`1 + 2 g K/(K-1) - eps` is reached. -/
theorem noisy_latch {M : Set ℝ} {R eps rho g : ℝ} {K : ℕ} (K2 : 2 ≤ K) (g0 : 0 ≤ g)
    (hM : Masses M R) (e0 : 0 < eps) (e1 : eps ≤ 1)
    (hr : 1 + 2 * g * K / (K - 1) - eps < rho) :
    ∃ (q : ℝ → Fin K) (Phi : Fin K → ℝ → ℝ → ℝ), (∀ j, Admissible (Phi j)) ∧
      ∀ m ∈ M, ∀ u0 > 0, ∀ reading : ℝ, |reading - log u0| ≤ g →
        Serves (Phi (q reading)) m u0 eps rho := by
  have K1 : (1:ℝ) < K := by exact_mod_cast K2
  have Km : (0:ℝ) < K - 1 := by linarith
  set l0 := 2 * g * K / (K - 1) with hl0
  have l00 : 0 ≤ l0 := by positivity
  set e := (max 0 (1 + l0 - rho) + eps) / 2 with he
  have m1 : max 0 (1 + l0 - rho) < eps := max_lt e0 (by linarith)
  have e0' : 0 < e := by have := le_max_left (0:ℝ) (1 + l0 - rho); rw [he]; linarith
  have ee : e < eps := by rw [he]; linarith
  set l := rho - 1 + e with hl
  have d0 : l0 < l := by
    have := le_max_right (0:ℝ) (1 + l0 - rho)
    rw [hl, he]; linarith
  set w := l - 2 * g with hw
  have gl : 2 * g ≤ l0 := by
    rw [hl0, le_div_iff₀ Km]; nlinarith
  have w0 : 0 < w := by rw [hw]; linarith
  have gap : 0 < (K - 1) * w - 2 * g := by
    have : l0 * (K - 1) = 2 * g * K := by rw [hl0]; field_simp
    have := mul_lt_mul_of_pos_right d0 Km
    rw [hw]; nlinarith
  set al := ((K - 1) * w - 2 * g) / 2 with hal
  have al0 : 0 < al := by positivity
  set lam := exp (-l) with hlam
  have lam0 : 0 < lam := exp_pos _
  have l'0 : 0 < l := by linarith
  have lam1 : lam ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have lw : log (1/lam) = l := by rw [hlam, one_div, log_inv, log_exp, neg_neg]
  have rw' : rho = 1 + log (1/lam) - e := by rw [lw, hl]; ring
  have R1 : 1 ≤ R := hM.one_le R hM.max_mem
  set Ks := stiff al lam eps e rho R with hKs
  have Ks0 : 0 < Ks := stiff_pos al0 lam0 e0' ee (by linarith) (by linarith)
  set S : ℤ → Set ℝ := fun j => Set.range (fun k : ℤ => (K * (k:ℝ) + (j:ℝ)) * w + g) with hS
  have KZ : (0:ℤ) < K := by exact_mod_cast (by omega : 0 < K)
  set q : ℝ → Fin K := fun y => ⟨(⌈y / w⌉ % (K:ℤ)).toNat, by
    have a := Int.emod_nonneg ⌈y / w⌉ KZ.ne'
    have b := Int.emod_lt_of_pos ⌈y / w⌉ KZ
    omega⟩ with hq
  refine ⟨q, fun j => comb (S (j:ℕ)) al lam rho Ks, fun j => ?_,
    fun m hm u0 u00 y hy => ?_⟩
  · exact comb_admissible lam0 (by linarith) (by rw [lw, hl]; linarith) Ks0.le
  set n := ⌈y / w⌉ with hn
  set c := exp (n * w + g) with hc
  have jq : (((q y : ℕ)) : ℤ) = n % K := by
    show (((n % (K:ℤ)).toNat : ℕ) : ℤ) = n % K
    have := Int.emod_nonneg n KZ.ne'
    omega
  have lc : log c = n * w + g := log_exp _
  have hi : y ≤ n * w := by
    have := Int.le_ceil (y / w)
    rwa [div_le_iff₀ w0] at this
  have lo : n * w - w < y := by
    have := Int.ceil_lt_add_one (y / w)
    rw [← hn] at this
    have : (n:ℝ) - 1 < y / w := by linarith
    rw [lt_div_iff₀ w0] at this; nlinarith
  obtain ⟨y1, y2⟩ := abs_le.mp hy
  have cu : u0 ≤ c := by
    rw [← exp_log u00]; exact exp_le_exp.mpr (by linarith)
  have cl : c * lam ≤ u0 := by
    rw [hc, hlam, ← exp_add, ← exp_log u00]
    exact exp_le_exp.mpr (by rw [hw] at lo ⊢; linarith)
  have hp : log c ∈ S ((q y : ℕ) : ℤ) := by
    refine ⟨n / K, ?_⟩
    have h : (K:ℤ) * (n / K) + n % K = n := Int.mul_ediv_add_emod n K
    have : ((K:ℝ) * ((n / (K:ℤ) : ℤ) : ℝ) + (((q y : ℕ) : ℤ) : ℝ)) = (n:ℝ) := by
      rw [jq]; exact_mod_cast h
    show ((K:ℝ) * ((n / (K:ℤ) : ℤ) : ℝ) + (((q y : ℕ) : ℤ) : ℝ)) * w + g = log c
    rw [this, lc]
  have iso : ∀ t ∈ S ((q y : ℕ) : ℤ), t ≠ log c →
      t + 2 * al ≤ log u0 ∨ log c + 2 * al ≤ t := by
    rintro t ⟨k, rfl⟩ ne
    obtain ⟨k0, hk0⟩ := hp
    simp only at hk0 ne ⊢
    have kk : k ≠ k0 := fun h => ne (by rw [h]; exact hk0)
    have al2 : 2 * al = (K - 1) * w - 2 * g := by rw [hal]; ring
    rw [al2]
    rw [lc] at hk0 ⊢
    have Kw : (0:ℝ) ≤ K * w := by positivity
    rcases lt_or_gt_of_ne kk with h | h
    · left
      have : (k:ℝ) + 1 ≤ k0 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left this Kw
      nlinarith
    · right
      have : (k0:ℝ) + 1 ≤ k := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_left this Kw
      nlinarith
  have := comb_serves (R := R) (m := m) (eps := eps) (e := e) (S := S ((q y : ℕ) : ℤ)) al0 lam0 lam1
    e0' ee e1 (exp_pos _ : 0 < c) hp iso cl cu (hM.one_le m hm) (hM.le_max m hm)
  rw [← rw', ← hKs] at this
  exact this

end ImpactAbsorption

namespace ImpactAbsorption

open Real Set ImpactCore

/-- The trivial lower bound that covers `l(A) = 0`: one arrival already forces `rho >= 1 - eps`. -/
theorem point_lower {Phi : ℝ → ℝ → ℝ} {m u0 eps rho : ℝ} (m1 : 0 < m) (u00 : 0 < u0)
    (s : Serves Phi m u0 eps rho) : 1 - eps ≤ rho := by
  obtain ⟨hlim, hstop, v, mv⟩ := s
  have B : ∀ x ∈ Icc (0:ℝ) 1, u0 - rho * u0 * x ≤ v x := by
    intro x hx
    have mono : MonotoneOn (fun x => v x + rho * u0 * x) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (f' := fun x => -(Phi x (v x) / m) + rho * u0)
        (fun y hy => ((mv.ode y hy).continuousWithinAt).add
          (continuous_const.mul continuous_id).continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      · have := ((mv.ode y (interior_subset hy)).mono interior_subset).add
          (((hasDerivAt_id y).const_mul (rho * u0)).hasDerivWithinAt (s := interior (Icc (0:ℝ) 1)))
        exact this.congr_deriv (by rw [mul_one])
      · have yI := interior_subset hy
        have := hlim y yI v ⟨mv.init, fun t ht => mv.pos t ⟨ht.1, ht.2.trans yI.2⟩,
          fun t ht => (mv.ode t ⟨ht.1, ht.2.trans yI.2⟩).mono (Icc_subset_Icc_right yI.2)⟩
        have : Phi y (v y) / m ≤ rho * u0 := by
          rw [div_le_iff₀ m1]; linarith
        linarith
    have := mono (left_mem_Icc.mpr zero_le_one) hx hx.1
    simp only [mv.init, mul_zero, add_zero] at this
    linarith
  have a := B 1 (right_mem_Icc.mpr zero_le_one)
  have b := hstop v mv
  have : (1 - eps) * u0 ≤ rho * u0 := by linarith
  exact le_of_mul_le_mul_right this u00

end ImpactAbsorption
