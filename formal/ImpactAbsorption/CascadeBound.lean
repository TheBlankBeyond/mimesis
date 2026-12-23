import ImpactAbsorption.UnlimitedMass

/-!
# The cascade lower bound

Speed levels `lam * exp (j*d)` with `d = log (1/lam) / n`. `F i y` is the distribution function of a sum of `i+1`
unit exponential variables, defined by iterated integrals.
-/

namespace ImpactCore

open Real Set Filter Topology MeasureTheory intervalIntegral

variable {R lam eps rho : ℝ} {Phi : ℝ → ℝ → ℝ}

/-- While the heavier body `p` (mass `Mh`, speed level `a`) is under the barrier `t` (mass `m`,
started at `B`), the force is at most `rho * m * B`. -/
lemma under_barrier (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho)
    {m Mh a B X y y' : ℝ} {t p : ℝ → ℝ} (rpos : 0 ≤ rho) (hm : m ∈ Icc 1 R) (mM : m ≤ Mh)
    (a0 : 0 < a) (al : lam ≤ a) (a1 : a ≤ 1) (B1 : B ≤ 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hy' : y' ∈ Icc (0:ℝ) 1) (mt : Motion Phi m B y' t) (hp : Motion Phi Mh a y p)
    (hX : X ∈ Icc 0 y') (above : ∀ s ∈ Icc 0 X, a ≤ t s) :
    ∀ x ∈ Icc 0 y, x ≤ X → Phi x (p x) ≤ rho * m * B := by
  intro x hx xX
  have hS := hP.toS
  have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
  have Mh0 : 0 < Mh := m0.trans_le mM
  have sub' : Icc 0 y' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy'.2
  have sub : Icc 0 y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy.2
  have tc : ContinuousOn t (Icc 0 y') := fun s hs => (mt.ode s hs).continuousWithinAt
  have pc : ContinuousOn p (Icc 0 y) := fun s hs => (hp.ode s hs).continuousWithinAt
  have panti : AntitoneOn p (Icc 0 y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) pc
      (fun x hx => (hp.ode x (interior_subset hx)).mono interior_subset) (fun x hx => ?_)
    have xI := interior_subset hx
    exact neg_nonpos.mpr (div_nonneg (hP.nonneg x (sub xI) _ (hp.pos x xI)) Mh0.le)
  have ple : ∀ s ∈ Icc 0 y, p s ≤ a := fun s hs =>
    hp.init ▸ panti (left_mem_Icc.mpr hy.1) hs hs.1
  have x1 := sub hx
  have px := hp.pos x hx
  have pxa := ple x hx
  have xy' : Icc 0 x ⊆ Icc 0 y' := Icc_subset_Icc_right (xX.trans hX.2)
  have xy : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right hx.2
  have tge : ∀ s ∈ Icc 0 x, a ≤ t s := fun s hs => above s ⟨hs.1, hs.2.trans xX⟩
  have t1 : ∀ s ∈ Icc 0 x, t s ≤ B := by
    intro s hs
    have an : AntitoneOn t (Icc 0 y') := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) tc
        (fun z hz => (mt.ode z (interior_subset hz)).mono interior_subset) (fun z hz => ?_)
      have zI := interior_subset hz
      exact neg_nonpos.mpr (div_nonneg (hP.nonneg z (sub' zI) _ (mt.pos z zI)) m0.le)
    have := an (left_mem_Icc.mpr hy'.1) (xy' hs) hs.1
    rwa [mt.init] at this
  have xx : x ∈ Icc 0 x := right_mem_Icc.mpr hx.1
  obtain ⟨w, wx, wode⟩ := clamped_solve hS (d := p x) (U := 1) (X := x) (m := m) (u1 := p x)
    (t0 := x) (β := t) px (pxa.trans a1) x1.2 xx hm.1 (tc.mono xy')
    (fun s hs => ⟨pxa.trans (tge s hs), (t1 s hs).trans B1⟩)
  set cl := fun s => min (max (w s) (p x)) (t s) with hcl
  have wc : ContinuousOn w (Icc 0 x) := fun s hs => (wode s hs).continuousWithinAt
  have clpos : ∀ s ∈ Icc 0 x, 0 < cl s := fun s hs =>
    lt_min (lt_of_lt_of_le px (le_max_right _ _)) (a0.trans_le (tge s hs))
  have wanti : AntitoneOn w (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) wc
      (fun z hz => (wode z (interior_subset hz)).mono interior_subset) (fun z hz => ?_)
    have zI := interior_subset hz
    exact neg_nonpos.mpr (div_nonneg
      (hP.nonneg z (sub (xy zI)) _ (clpos z zI)) m0.le)
  have wge : ∀ s ∈ Icc 0 x, p x ≤ w s := fun s hs => wx ▸ wanti hs xx hs.2
  have wle : ∀ s ∈ Icc 0 x, w s ≤ t s := by
    intro q hq
    by_contra hn
    push Not at hn
    let Z := Icc q x ∩ {s | w s ≤ t s}
    have qx : Icc q x ⊆ Icc 0 x := Icc_subset_Icc_left hq.1
    have Zcl : IsClosed Z := isClosed_Icc.isClosed_le (wc.mono qx) (tc.mono (qx.trans xy'))
    have Zbd : BddBelow Z := ⟨q, fun s hs => hs.1.1⟩
    set c := sInf Z with hc
    have cZ : c ∈ Z := Zcl.csInf_mem ⟨x, ⟨hq.2, le_rfl⟩, by
      show w x ≤ t x
      rw [wx]; exact pxa.trans (tge x xx)⟩ Zbd
    have qc : Icc q c ⊆ Icc 0 x := Icc_subset_Icc hq.1 cZ.1.2
    have flat : ∀ s ∈ Icc q c, (w s - t s) = w q - t q := by
      refine constant_of_has_deriv_right_zero ((wc.mono qc).sub (tc.mono (qc.trans xy')))
        (fun s hs => ?_)
      have s0 := qc (Ico_subset_Icc_self hs)
      have gt : t s < w s := by
        by_contra hn'
        push Not at hn'
        have : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans cZ.1.2⟩, hn'⟩
        exact absurd (csInf_le Zbd this) (not_le.mpr hs.2)
      have e : min (max (w s) (p x)) (t s) = t s := by
        rw [max_eq_left (wge s s0), min_eq_right gt.le]
      have d1 := (wode s s0).mono qc
      have d2 := (mt.ode s (xy' s0)).mono (qc.trans xy')
      rw [e] at d1
      have d := d1.sub d2
      rw [sub_self] at d
      exact d.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have f := flat c (right_mem_Icc.mpr cZ.1.1)
    have : w c ≤ t c := cZ.2
    linarith
  have mw : Motion Phi m (w 0) x w := by
    refine ⟨rfl, fun s hs => px.trans_le (wge s hs), fun s hs => ?_⟩
    have e : min (max (w s) (p x)) (t s) = w s := by
      rw [max_eq_left (wge s hs), min_eq_left (wle s hs)]
    have d := wode s hs
    rwa [e] at d
  have i0 : (0:ℝ) ∈ Icc 0 x := left_mem_Icc.mpr hx.1
  have w01 : w 0 ≤ B := (wle 0 i0).trans (t1 0 i0)
  -- the lighter body came from at least a
  have w0a : a ≤ w 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨K, hK⟩ := hP.lip (p x) 1 px
    let Z := Icc (0:ℝ) x ∩ {s | p s ≤ w s}
    have Zcl : IsClosed Z := isClosed_Icc.isClosed_le (pc.mono xy) wc
    have Zbd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
    set c := sInf Z with hc
    have cZ : c ∈ Z := Zcl.csInf_mem ⟨x, xx, by
      show p x ≤ w x
      rw [wx]⟩ Zbd
    have c0 : 0 < c := lt_of_le_of_ne cZ.1.1 (fun e => by
      have q : p c ≤ w c := cZ.2
      rw [← e, hp.init] at q; linarith)
    have cx : Icc 0 c ⊆ Icc 0 x := Icc_subset_Icc_right cZ.1.2
    set k : ℝ := K / Mh with hk
    have mon : MonotoneOn (fun s => (p s - w s) * exp (k * s)) (Icc 0 c) := by
      have dd : ∀ s ∈ Icc 0 c, HasDerivWithinAt (fun s => (p s - w s) * exp (k * s))
          ((-(Phi s (p s) / Mh) - -(Phi s (w s) / m)) * exp (k * s)
            + (p s - w s) * (exp (k * s) * (k * 1))) (Icc 0 c) s := by
        intro s hs
        exact (((hp.ode s (xy (cx hs))).mono (cx.trans xy)).sub
          ((mw.ode s (cx hs)).mono cx)).mul
          (((hasDerivAt_id s).const_mul k).exp.hasDerivWithinAt)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun s hs => (dd s hs).continuousWithinAt)
        (fun s hs => (dd s (interior_subset hs)).mono interior_subset) (fun s hs => ?_)
      rw [interior_Icc] at hs
      have sc := Ioo_subset_Icc_self hs
      have sx := cx sc
      have lt : w s < p s := by
        by_contra hn'
        push Not at hn'
        have : s ∈ Z := ⟨⟨sx.1, sx.2⟩, hn'⟩
        exact absurd (csInf_le Zbd this) (not_le.mpr hs.2)
      have wI : w s ∈ Icc (p x) 1 := ⟨wge s sx, (wle s sx).trans ((t1 s sx).trans B1)⟩
      have pI : p s ∈ Icc (p x) 1 := ⟨(wge s sx).trans lt.le, (ple s (xy sx)).trans a1⟩
      have l := (hK s (sub (xy sx))).dist_le_mul _ pI _ wI
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr lt)] at l
      have l2 : Phi s (p s) - Phi s (w s) ≤ K * (p s - w s) := (le_abs_self _).trans l
      have pos := hP.nonneg s (sub (xy sx)) _ (mw.pos s sx)
      have mass : Phi s (w s) / Mh ≤ Phi s (w s) / m := div_le_div_of_nonneg_left pos m0 mM
      have q : (Phi s (p s) - Phi s (w s)) / Mh ≤ k * (p s - w s) := by
        rw [hk, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right l2 Mh0.le
      have q2 : (Phi s (p s) - Phi s (w s)) / Mh = Phi s (p s) / Mh - Phi s (w s) / Mh := by ring
      have main : 0 ≤ (-(Phi s (p s) / Mh) - -(Phi s (w s) / m)) + (p s - w s) * k := by
        nlinarith
      have := mul_nonneg main (exp_pos (k * s)).le
      nlinarith
    have mm := mon (left_mem_Icc.mpr c0.le) (right_mem_Icc.mpr c0.le) c0.le
    simp only [mul_zero, exp_zero, mul_one, hp.init] at mm
    have q : p c ≤ w c := cZ.2
    have : (p c - w c) * exp (k * c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
    linarith
  have lim := hr.limit m hm (w 0) ⟨al.trans w0a, w01.trans B1⟩ x x1 w mw
  rw [wx] at lim
  exact lim.trans (mul_le_mul_of_nonneg_left w01 (mul_nonneg rpos m0.le))

/-- `F i y = P(Gamma_{i+1} <= y)`. -/
noncomputable def F : ℕ → ℝ → ℝ
  | 0, y => 1 - exp (-(max y 0))
  | i + 1, y => ∫ w in (0:ℝ)..(max y 0), F i (y - w) * exp (-w)

lemma F_cont : ∀ i, Continuous (F i)
  | 0 => by
    show Continuous fun y => 1 - exp (-(max y 0))
    fun_prop
  | i + 1 => by
    have h := F_cont i
    show Continuous fun y => ∫ w in (0:ℝ)..(max y 0), F i (y - w) * exp (-w)
    exact continuous_parametric_intervalIntegral_of_continuous (by fun_prop) (by fun_prop)

lemma F_nonneg : ∀ i y, 0 ≤ F i y
  | 0, y => by
    have : exp (-(max y 0)) ≤ 1 := by
      rw [← exp_zero]; exact exp_le_exp.mpr (by simp)
    show 0 ≤ 1 - exp (-(max y 0))
    linarith
  | i + 1, y => integral_nonneg (le_max_right _ _)
      (fun w _ => mul_nonneg (F_nonneg i _) (exp_pos _).le)

lemma F_zero : ∀ i y, y ≤ 0 → F i y = 0
  | 0, y, h => by
    show 1 - exp (-(max y 0)) = 0
    simp [max_eq_right h]
  | i + 1, y, h => by
    show (∫ w in (0:ℝ)..(max y 0), F i (y - w) * exp (-w)) = 0
    rw [max_eq_right h, integral_same]

/-- The integration window of `F (i+1)` can be enlarged. -/
lemma F_succ (i : ℕ) {y W : ℝ} (h : max y 0 ≤ W) :
    (∫ w in (0:ℝ)..W, F i (y - w) * exp (-w)) = F (i+1) y := by
  have c : Continuous fun w => F i (y - w) * exp (-w) := by
    have := F_cont i; fun_prop
  have z : (∫ w in (max y 0)..W, F i (y - w) * exp (-w)) = 0 := by
    refine (integral_congr (g := fun _ => (0:ℝ)) (fun w hw => ?_)).trans (by simp)
    rw [uIcc_of_le h] at hw
    have : y - w ≤ 0 := by
      have := le_max_left y 0; linarith [hw.1]
    simp [F_zero i _ this]
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 (max y 0))
    (c.intervalIntegrable (max y 0) W), z, add_zero]
  rfl

lemma F_mono : ∀ i, Monotone (F i)
  | 0 => fun a b h => by
    have : exp (-(max b 0)) ≤ exp (-(max a 0)) :=
      exp_le_exp.mpr (neg_le_neg (max_le_max h le_rfl))
    show 1 - exp (-(max a 0)) ≤ 1 - exp (-(max b 0))
    linarith
  | i + 1 => fun a b h => by
    have c : ∀ z, Continuous fun w => F i (z - w) * exp (-w) := by
      intro z; have := F_cont i; fun_prop
    have m1 : (∫ w in (0:ℝ)..(max a 0), F i (a - w) * exp (-w))
        ≤ ∫ w in (0:ℝ)..(max b 0), F i (a - w) * exp (-w) :=
      integral_mono_interval le_rfl (le_max_right _ _) (max_le_max h le_rfl)
        (ae_of_all _ (fun w => mul_nonneg (F_nonneg i _) (exp_pos _).le))
        ((c a).intervalIntegrable _ _)
    have m2 : (∫ w in (0:ℝ)..(max b 0), F i (a - w) * exp (-w))
        ≤ ∫ w in (0:ℝ)..(max b 0), F i (b - w) * exp (-w) :=
      integral_mono_on (le_max_right _ _) ((c a).intervalIntegrable _ _)
        ((c b).intervalIntegrable _ _)
        (fun w _ => mul_le_mul_of_nonneg_right (F_mono i (by linarith)) (exp_pos _).le)
    exact m1.trans m2

/-- Stroke bound (times `rho`) for a level with `k` levels above it, at `x = log m`. -/
noncomputable def Q (d : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 - exp (-d)) * (1 + ∑ i ∈ Finset.range k, F i (x - (i+1) * d))

lemma Q_cont (d : ℝ) (k : ℕ) : Continuous (Q d k) := by
  have : ∀ i, Continuous (F i) := F_cont
  unfold Q; fun_prop

lemma Q_le_succ {d : ℝ} (d0 : 0 ≤ d) (k : ℕ) (x : ℝ) : Q d k x ≤ Q d (k+1) x := by
  have g : 0 ≤ 1 - exp (-d) := by
    have : exp (-d) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    linarith
  unfold Q; rw [Finset.sum_range_succ]
  exact mul_le_mul_of_nonneg_left (by linarith [F_nonneg k (x - (k+1) * d)]) g

lemma Q_mono {d : ℝ} (d0 : 0 ≤ d) (k : ℕ) : Monotone (Q d k) := by
  intro a b h
  have g : 0 ≤ 1 - exp (-d) := by
    have : exp (-d) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    linarith
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) g
  exact F_mono i (by linarith)

/-- The layer-cake recursion solved by `Q`. -/
lemma Q_rec {d : ℝ} (d0 : 0 ≤ d) (k : ℕ) (x : ℝ) :
    Q d (k+1) x = (1 - exp (-d))
      + ∫ w in (0:ℝ)..(max (x-d) 0), Q d k (x - d - w) * exp (-w) := by
  set W := max (x-d) 0 with hW
  set g := 1 - exp (-d) with hg
  have c : ∀ i, Continuous fun w => F i (x - d - w - (i+1) * d) * exp (-w) := by
    intro i; have := F_cont i; fun_prop
  have ce : Continuous fun w : ℝ => exp (-w) := by fun_prop
  have e1 : (∫ w in (0:ℝ)..W, exp (-w)) = F 0 (x - d) := by
    rw [integral_comp_neg (fun w => exp w), integral_exp, neg_zero, exp_zero]
    rfl
  have e2 : ∀ i : ℕ, (∫ w in (0:ℝ)..W, F i (x - d - w - (i+1) * d) * exp (-w))
      = F (i+1) (x - ((i+1 : ℕ) + 1) * d) := by
    intro i
    have le : max (x - ((i+1 : ℕ) + 1) * d) 0 ≤ W := by
      refine max_le_max ?_ le_rfl
      have : (0:ℝ) ≤ (i:ℝ) * d := mul_nonneg (Nat.cast_nonneg i) d0
      push_cast; nlinarith
    rw [← F_succ i le]
    refine integral_congr (fun w _ => ?_)
    have : x - d - w - ((i:ℝ)+1) * d = x - (((i+1 : ℕ) : ℝ) + 1) * d - w := by push_cast; ring
    simp only [this]
  have e3 : (∫ w in (0:ℝ)..W, Q d k (x - d - w) * exp (-w))
      = g * (F 0 (x - d) + ∑ i ∈ Finset.range k, F (i+1) (x - ((i+1 : ℕ) + 1) * d)) := by
    have : (fun w => Q d k (x - d - w) * exp (-w)) = fun w =>
        g * (exp (-w) + ∑ i ∈ Finset.range k, F i (x - d - w - (i+1) * d) * exp (-w)) := by
      funext w
      unfold Q
      rw [← hg, ← Finset.sum_mul]; ring
    rw [this, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (ce.intervalIntegrable _ _) ((continuous_finsetSum _ fun i _ => c i).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun i _ => (c i).intervalIntegrable _ _), e1,
      Finset.sum_congr rfl (fun i _ => e2 i)]
  rw [e3]
  unfold Q
  rw [← hg, Finset.sum_range_succ']
  have : x - (((0:ℕ):ℝ) + 1) * d = x - d := by simp
  rw [this]; ring

/-- First time the barrier (started at `B`) reaches level `a`, or `1`. -/
lemma barrier_time (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho) (hR : 1 ≤ R)
    (lam0 : 0 < lam) (e0 : 0 < eps) (e1 : eps < 1) {m a B S : ℝ} (hm : m ∈ Icc 1 R)
    (al : lam ≤ a) (aB : a ≤ B) (B1 : B ≤ 1)
    (IH : ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m B x v → v x ≤ a → S ≤ rho * x) :
    ∃ y' ∈ Icc (0:ℝ) 1, ∃ t, Motion Phi m B y' t ∧ ∃ X ∈ Icc (0:ℝ) y',
      (∀ s ∈ Icc 0 X, a ≤ t s) ∧ (S ≤ rho * X ∨ X = 1) := by
  have hM := masses_Icc hR
  have a0 : 0 < a := lam0.trans_le al
  obtain ⟨_, y', hy', t, mt, _, tend, _⟩ := follow hM hP.toS hr lam0 e0 e1 hm
    (show B ∈ Icc lam 1 from ⟨al.trans aB, B1⟩) (d := eps * lam) (mul_pos e0 lam0) le_rfl
  have da : eps * lam < a := (mul_lt_of_lt_one_left lam0 e1).trans_le al
  have tc : ContinuousOn t (Icc 0 y') := fun s hs => (mt.ode s hs).continuousWithinAt
  have sub' : Icc 0 y' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy'.2
  refine ⟨y', hy', t, mt, ?_⟩
  by_cases h : ∀ s ∈ Icc (0:ℝ) y', a < t s
  · have y1 : y' = 1 := by
      rcases tend with e | e
      · exact e
      · have := h y' (right_mem_Icc.mpr hy'.1)
        linarith
    exact ⟨y', right_mem_Icc.mpr hy'.1, fun s hs => (h s hs).le, Or.inr y1⟩
  push Not at h
  obtain ⟨z, hz, tz⟩ := h
  let Z := Icc (0:ℝ) y' ∩ t ⁻¹' Iic a
  have Zcl : IsClosed Z := tc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Zbd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  set X := sInf Z with hX
  have XZ : X ∈ Z := Zcl.csInf_mem ⟨z, hz, tz⟩ Zbd
  have before : ∀ s ∈ Ico 0 X, a < t s := by
    intro s hs
    by_contra hn
    push Not at hn
    have : s ∈ Z := ⟨⟨hs.1, hs.2.le.trans XZ.1.2⟩, hn⟩
    exact absurd (csInf_le Zbd this) (not_le.mpr hs.2)
  have tX : t X = a := by
    refine le_antisymm XZ.2 ?_
    by_contra hn
    push Not at hn
    rcases eq_or_lt_of_le aB with a1 | a1
    · have z0 : (0:ℝ) ∈ Z := ⟨left_mem_Icc.mpr hy'.1, by
        show t 0 ≤ a
        rw [mt.init, a1]⟩
      have X0 : X = 0 := le_antisymm (csInf_le Zbd z0) XZ.1.1
      rw [X0, mt.init] at hn
      linarith
    · obtain ⟨w, hw, tw⟩ := intermediate_value_Ioo' XZ.1.1
        (tc.mono (Icc_subset_Icc_right XZ.1.2))
        (show a ∈ Ioo (t X) (t 0) from ⟨hn, mt.init ▸ a1⟩)
      have := before w ⟨hw.1.le, hw.2⟩
      linarith
  refine ⟨X, XZ.1, fun s hs => ?_, Or.inl ?_⟩
  · rcases eq_or_lt_of_le hs.2 with e | lt
    · rw [e, tX]
    · exact (before s ⟨hs.1, lt⟩).le
  · have s1 : Icc 0 X ⊆ Icc 0 y' := Icc_subset_Icc_right XZ.1.2
    exact IH X (sub' XZ.1) t ⟨mt.init, fun s hs => mt.pos s (s1 hs),
      fun s hs => (mt.ode s (s1 hs)).mono s1⟩ tX.le

/-- Time spent below a threshold. -/
lemma integral_below {x c e : ℝ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) :
    (∫ s in (0:ℝ)..x, (Iio c).indicator (fun _ => e) s) = e * min x c := by
  have ae : (Ioc 0 x ∩ Iio c : Set ℝ) =ᵐ[volume] Ioc 0 (min x c) := by
    rw [← Ioc_inter_Iic]; exact ae_eq_set_inter (ae_eq_set.mpr (by simp)) Iio_ae_eq_Iic
  rw [integral_of_le x0, setIntegral_indicator measurableSet_Iio, setIntegral_const,
    measureReal_congr ae, Real.volume_real_Ioc_of_le (le_min x0 c0), smul_eq_mul]; ring

/-- **Layer-cake step for one pair of levels** `a` and `a * exp d`. -/
lemma cascade_step (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho) (hR : 1 ≤ R)
    (lam0 : 0 < lam) (e0 : 0 < eps) (e1 : eps < 1) (rpos : 0 < rho)
    {a d Mh y : ℝ} {σ : ℝ → ℝ} (d0 : 0 ≤ d) (al : lam ≤ a) (B1 : a * exp d ≤ 1)
    (hMh : Mh ∈ Icc 1 R) (σc : Continuous σ) (σ0 : ∀ z, 0 ≤ σ z)
    (IH : ∀ m ∈ Icc 1 R, ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m (a * exp d) x v → v x ≤ a →
      σ (log m) ≤ rho * x)
    {p : ℝ → ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hp : Motion Phi Mh a y p) :
    ∀ x ∈ Icc 0 y, a - p x ≤ a * (rho * x -
      ∫ w in (0:ℝ)..(max (log Mh - d) 0), min (rho * x) (σ (log Mh - d - w)) * exp (-w)) := by
  intro x hx
  have a0 : 0 < a := lam0.trans_le al
  have Mh0 : 0 < Mh := lt_of_lt_of_le one_pos hMh.1
  have aB : a ≤ a * exp d := le_mul_of_one_le_right a0.le (one_le_exp d0)
  have a1 : a ≤ 1 := aB.trans B1
  set L := log Mh - d with hL
  set W := max L 0 with hW
  have W0 : 0 ≤ W := le_max_right _ _
  have sub : Icc 0 y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy.2
  set U : Set (ℝ × ℝ) := {q | rho * q.1 < σ (L - q.2)} with hU
  have Uo : IsOpen U := isOpen_lt (by fun_prop) (σc.comp (by fun_prop))
  set h : ℝ → ℝ → ℝ := fun s w => U.indicator (fun q => exp (-q.2)) (s, w) with hh
  have hm : Measurable (fun q : ℝ × ℝ => h q.1 q.2) :=
    Measurable.indicator (by fun_prop) Uo.measurableSet
  have h0 : ∀ s w, 0 ≤ h s w := fun s w => indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hle : ∀ s w, h s w ≤ exp (-w) := fun s w =>
    indicator_le_self' (fun _ _ => (exp_pos _).le) _
  have ce : Continuous fun w : ℝ => exp (-w) := by fun_prop
  have hint : ∀ s, IntervalIntegrable (h s) volume 0 W := by
    intro s
    refine (ce.intervalIntegrable 0 W).mono_fun'
      (hm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    show ‖h s w‖ ≤ exp (-w)
    rw [Real.norm_of_nonneg (h0 _ _)]; exact hle _ _
  set r : ℝ → ℝ := fun s => 1 - ∫ w in (0:ℝ)..W, h s w with hr'
  have rmono : Monotone r := by
    intro s s' ss
    refine sub_le_sub_left (integral_mono_on W0 (hint s') (hint s) fun w _ => ?_) _
    by_cases q : (s', w) ∈ U
    · have q' : (s, w) ∈ U := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ss rpos.le) q
      simp only [hh, indicator_of_mem q, indicator_of_mem q', le_refl]
    · have : h s' w = 0 := by simp only [hh]; exact indicator_of_notMem q _
      rw [this]; exact h0 _ _
  clear_value h r
  -- the force is at most rho * a * Mh * r
  have force : ∀ s ∈ Icc 0 y, Phi s (p s) ≤ rho * a * Mh * r s := by
    intro s hs
    have s1 : Icc 0 s ⊆ Icc 0 y := Icc_subset_Icc_right hs.2
    have plim : Phi s (p s) ≤ rho * Mh * a :=
      hr.limit Mh hMh a ⟨al, a1⟩ s (sub hs) p ⟨hp.init, fun x hx => hp.pos x (s1 hx),
        fun x hx => (hp.ode x (s1 hx)).mono s1⟩
    have pos := hP.nonneg s (sub hs) _ (hp.pos s hs)
    have D : 0 < rho * a * Mh := mul_pos (mul_pos rpos a0) Mh0
    set q := Phi s (p s) / (rho * a * Mh) with hq
    have q0 : 0 ≤ q := div_nonneg pos D.le
    have q1 : q ≤ 1 := by rw [hq, div_le_one D]; linarith
    have under : ∀ w ∈ Ioo 0 W, (s, w) ∈ U → q ≤ exp (-w) := by
      intro w hw hU'
      have wL : w < L := by
        rcases lt_max_iff.mp hw.2 with c | c
        · exact c
        · exact absurd c (not_lt.mpr hw.1.le)
      set m := exp (log Mh - d - w) with hm'
      have lm : log m = L - w := by rw [hm', log_exp, hL]
      have mM : m ≤ Mh := by
        have : m ≤ exp (log Mh) := exp_le_exp.mpr (by linarith [hw.1])
        rwa [exp_log Mh0] at this
      have mI : m ∈ Icc 1 R := ⟨one_le_exp (by rw [← hL]; linarith), mM.trans hMh.2⟩
      obtain ⟨y', hy', t, mt, X, hX, above, hend⟩ := barrier_time hP hr hR lam0 e0 e1 mI al aB B1
        (S := σ (log m)) (IH m mI)
      have sX : s ≤ X := by
        rcases hend with e | e
        · have c : rho * s < σ (log m) := by rw [lm]; exact hU'
          exact ((mul_lt_mul_iff_right₀ rpos).mp (c.trans_le e)).le
        · rw [e]; exact (sub hs).2
      have u := under_barrier hP hr rpos.le mI mM a0 al a1 B1 hy hy' mt hp hX above s hs sX
      have key : rho * m * (a * exp d) = exp (-w) * (rho * a * Mh) := by
        have : m * exp d = Mh * exp (-w) := by
          rw [hm', ← exp_add, show log Mh - d - w + d = log Mh + -w by ring, exp_add, exp_log Mh0]
        linear_combination (rho * a) * this
      rw [hq, div_le_iff₀ D, ← key]; exact u
    have I1 : (∫ w in (0:ℝ)..W, h s w) ≤ 1 - q := by
      rcases eq_or_lt_of_le q0 with z | z
      · rw [← z, sub_zero]
        have i1 : (∫ w in (0:ℝ)..W, h s w) ≤ ∫ w in (0:ℝ)..W, exp (-w) :=
          integral_mono_on W0 (hint s) (ce.intervalIntegrable _ _) fun w _ => hle _ _
        rw [integral_comp_neg (fun w => exp w), integral_exp, neg_zero, exp_zero] at i1
        linarith [exp_pos (-W)]
      · set c := -log q with hc
        have c0 : 0 ≤ c := neg_nonneg.mpr (log_nonpos q0 q1)
        have i1 : (∫ w in (0:ℝ)..W, h s w)
            ≤ ∫ w in (0:ℝ)..W, (Iio c).indicator (fun w => exp (-w)) w + (Icc c c).indicator
              (fun w => exp (-w)) w := by
          have i2 : ∀ (V : Set ℝ), MeasurableSet V →
              IntervalIntegrable (V.indicator fun w => exp (-w)) volume 0 W := by
            intro V hV
            refine (ce.intervalIntegrable 0 W).mono_fun'
              ((ce.measurable.indicator hV).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
            show ‖V.indicator (fun w => exp (-w)) w‖ ≤ exp (-w)
            rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => (exp_pos _).le) _)]
            exact indicator_le_self' (fun _ _ => (exp_pos _).le) _
          refine integral_mono_on_of_le_Ioo W0 (hint s)
            ((i2 _ measurableSet_Iio).add (i2 _ measurableSet_Icc)) fun w hw => ?_
          have n1 : 0 ≤ (Iio c).indicator (fun w => exp (-w)) w :=
            indicator_nonneg (fun _ _ => (exp_pos _).le) _
          have n2 : 0 ≤ (Icc c c).indicator (fun w => exp (-w)) w :=
            indicator_nonneg (fun _ _ => (exp_pos _).le) _
          by_cases m : (s, w) ∈ U
          · have qw := under w hw m
            have wc : w ≤ c := by
              have := log_le_log z qw
              rw [log_exp] at this; linarith
            have e : h s w = exp (-w) := by simp only [hh]; exact indicator_of_mem m _
            rw [e]
            rcases eq_or_lt_of_le wc with q' | q'
            · have : (Icc c c).indicator (fun w => exp (-w)) w = exp (-w) :=
                indicator_of_mem (show w ∈ Icc c c from ⟨q'.ge, q'.le⟩) _
              linarith
            · have : (Iio c).indicator (fun w => exp (-w)) w = exp (-w) := indicator_of_mem q' _
              linarith
          · have : h s w = 0 := by simp only [hh]; exact indicator_of_notMem m _
            linarith
        have i3 : (∫ w in (0:ℝ)..W, (Iio c).indicator (fun w => exp (-w)) w + (Icc c c).indicator
              (fun w => exp (-w)) w) ≤ ∫ w in (0:ℝ)..c, exp (-w) := by
          have z2 : (Icc c c).indicator (fun w => exp (-w)) =ᵐ[volume] 0 := by
            apply indicator_meas_zero; simp
          have e : (∫ w in (0:ℝ)..W, (Iio c).indicator (fun w => exp (-w)) w + (Icc c c).indicator
              (fun w => exp (-w)) w) = ∫ w in (0:ℝ)..W, (Iio c).indicator (fun w => exp (-w)) w := by
            refine integral_congr_ae (z2.mono fun w hw _ => ?_)
            rw [hw]; simp
          rw [e, integral_of_le W0, integral_of_le c0, setIntegral_indicator measurableSet_Iio]
          refine setIntegral_mono_set (ce.integrableOn_Ioc) (ae_of_all _ fun w => (exp_pos _).le)
            (Filter.Eventually.of_forall fun w (hw : w ∈ Ioc 0 W ∩ Iio c) =>
              (⟨hw.1.1, (show w < c from hw.2).le⟩ : w ∈ Ioc 0 c))
        have i4 : (∫ w in (0:ℝ)..c, exp (-w)) = 1 - q := by
          rw [integral_comp_neg (fun w => exp w), integral_exp, neg_zero, exp_zero, hc, neg_neg,
            exp_log z]
        linarith
    have : q ≤ r s := by simp only [hr']; linarith
    rw [hq, div_le_iff₀ D] at this
    linarith
  -- integrate
  have x1 : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right hx.2
  have pc : ContinuousOn p (Icc 0 x) := fun s hs => ((hp.ode s (x1 hs)).mono x1).continuousWithinAt
  have fc : ContinuousOn (fun s => -(Phi s (p s) / Mh)) (Icc 0 x) := by
    refine (ContinuousOn.div_const ?_ _).neg
    exact hP.cont.comp (continuousOn_id.prodMk pc)
      (fun s hs => ⟨sub (x1 hs), hp.pos s (x1 hs)⟩)
  have fi : IntervalIntegrable (fun s => -(Phi s (p s) / Mh)) volume 0 x :=
    fc.intervalIntegrable_of_Icc hx.1
  have ftc : (∫ s in (0:ℝ)..x, -(Phi s (p s) / Mh)) = p x - a := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 pc (fun s hs => ?_) fi, hp.init]
    exact (hp.ode s (x1 (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))
  have ri : IntervalIntegrable r volume 0 x := rmono.intervalIntegrable
  have low : (∫ s in (0:ℝ)..x, -(rho * a) * r s) ≤ p x - a := by
    rw [← ftc]
    refine integral_mono_on hx.1 (ri.const_mul _) fi fun s hs => ?_
    have := force s (x1 hs)
    have : Phi s (p s) / Mh ≤ rho * a * r s := by rw [div_le_iff₀ Mh0]; linarith
    linarith
  -- swap the integrals
  have inner : ∀ w, (∫ s in (0:ℝ)..x, h s w) = exp (-w) * min x (σ (L - w) / rho) := by
    intro w
    rw [← integral_below hx.1 (div_nonneg (σ0 _) rpos.le)]
    refine integral_congr fun s _ => ?_
    have iff : (s, w) ∈ U ↔ s ∈ Iio (σ (L - w) / rho) := by
      show rho * s < σ (L - w) ↔ s < σ (L - w) / rho
      rw [lt_div_iff₀ rpos, mul_comm]
    by_cases m : (s, w) ∈ U
    · simp only [hh, indicator_of_mem m, indicator_of_mem (iff.mp m)]
    · simp only [hh, indicator_of_notMem m, indicator_of_notMem (mt iff.mpr m)]
  have swap : (∫ s in (0:ℝ)..x, ∫ w in (0:ℝ)..W, h s w)
      = ∫ w in (0:ℝ)..W, ∫ s in (0:ℝ)..x, h s w := by
    have Hi : Integrable (Function.uncurry h)
        ((volume.restrict (uIoc 0 x)).prod (volume.restrict (Ioc 0 W))) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) x)) := by
        rw [uIoc_of_le hx.1]; infer_instance
      have Gi : Integrable (fun q : ℝ × ℝ => (1:ℝ) * exp (-q.2))
          ((volume.restrict (uIoc 0 x)).prod (volume.restrict (Ioc 0 W))) :=
        Integrable.mul_prod (integrable_const (1:ℝ)) ce.integrableOn_Ioc
      refine Gi.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      show ‖h q.1 q.2‖ ≤ 1 * exp (-q.2)
      rw [Real.norm_of_nonneg (h0 _ _), one_mul]; exact hle _ _
    simp only [integral_of_le W0]
    exact intervalIntegral_integral_swap Hi
  have gi : IntervalIntegrable (fun s => ∫ w in (0:ℝ)..W, h s w) volume 0 x := by
    have : (fun s => ∫ w in (0:ℝ)..W, h s w) = fun s => 1 - r s := by
      funext s; simp only [hr']; ring
    rw [this]; exact intervalIntegrable_const.sub ri
  have total : rho * (∫ s in (0:ℝ)..x, r s)
      = rho * x - ∫ w in (0:ℝ)..W, min (rho * x) (σ (L - w)) * exp (-w) := by
    have e1' : (∫ s in (0:ℝ)..x, r s) = x - ∫ w in (0:ℝ)..W, exp (-w) * min x (σ (L - w) / rho) := by
      simp only [hr']
      rw [intervalIntegral.integral_sub intervalIntegrable_const gi, swap,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      simp only [inner]
    rw [e1', mul_sub, ← intervalIntegral.integral_const_mul]
    congr 1
    refine integral_congr fun w _ => ?_
    have : rho * min x (σ (L - w) / rho) = min (rho * x) (σ (L - w)) := by
      rw [mul_min_of_nonneg _ _ rpos.le, mul_div_cancel₀ _ rpos.ne']
    simp only [← this]; ring
  have c1 : (∫ s in (0:ℝ)..x, -(rho * a) * r s) = -(a * (rho * (∫ s in (0:ℝ)..x, r s))) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [c1, total] at low
  linarith

/-- Induction over the levels. `B` is a speed level with `k` further levels above it. -/
lemma cascade_levels (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho) (hR : 1 ≤ R)
    (lam0 : 0 < lam) (e0 : 0 < eps) (e1 : eps < 1) (rpos : 0 < rho) {d : ℝ} (d0 : 0 ≤ d) :
    ∀ (k : ℕ) (a : ℝ), lam ≤ a * exp (-d) → a * exp (k * d) ≤ 1 →
      ∀ m ∈ Icc 1 R, ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m a x v → v x ≤ a * exp (-d) →
        Q d k (log m) ≤ rho * x := by
  have ed : exp (-d) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  have base : ∀ a, lam ≤ a * exp (-d) →
      a ∈ Icc lam 1 → lam ≤ a ∧ 0 < a := by
    intro a _ h; exact ⟨h.1, lam0.trans_le h.1⟩
  intro k
  induction k with
  | zero =>
    intro a al a1 m hm x hx v hv vx
    rw [Nat.cast_zero, zero_mul, exp_zero, mul_one] at a1
    have a0 : 0 < a := by
      rcases lt_or_ge 0 a with h | h
      · exact h
      · have := mul_nonpos_of_nonpos_of_nonneg h (exp_pos (-d)).le
        linarith
    have la : lam ≤ a := al.trans (mul_le_of_le_one_right a0.le ed)
    have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
    have vc : ContinuousOn v (Icc 0 x) := fun s hs => (hv.ode s hs).continuousWithinAt
    have mon : MonotoneOn (fun s => v s + rho * a * s) (Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (vc.add (continuousOn_const.mul continuousOn_id))
        (f' := fun s => -(Phi s (v s) / m) + rho * a * 1)
        (fun s hs => ((hv.ode s (interior_subset hs)).add
          (((hasDerivAt_id s).const_mul (rho * a)).hasDerivWithinAt)).mono interior_subset)
        (fun s hs => ?_)
      have sI := interior_subset hs
      have s1 : Icc 0 s ⊆ Icc 0 x := Icc_subset_Icc_right sI.2
      have u := hr.limit m hm a ⟨la, a1⟩ s ⟨sI.1, sI.2.trans hx.2⟩ v
        ⟨hv.init, fun z hz => hv.pos z (s1 hz), fun z hz => (hv.ode z (s1 hz)).mono s1⟩
      have : Phi s (v s) / m ≤ rho * a := by rw [div_le_iff₀ m0]; linarith
      linarith
    have := mon (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
    simp only [hv.init, mul_zero, add_zero] at this
    have : a * (1 - exp (-d)) ≤ a * (rho * x) := by nlinarith
    have := le_of_mul_le_mul_left this a0
    simpa [Q] using this
  | succ k ih =>
    intro a al a1 m hm x hx v hv vx
    have a0 : 0 < a := by
      rcases lt_or_ge 0 a with h | h
      · exact h
      · have := mul_nonpos_of_nonpos_of_nonneg h (exp_pos (-d)).le
        linarith
    have la : lam ≤ a := al.trans (mul_le_of_le_one_right a0.le ed)
    have eq : a * exp d * exp (k * d) = a * exp (((k+1 : ℕ) : ℝ) * d) := by
      rw [mul_assoc, ← exp_add]; push_cast; ring_nf
    have B1 : a * exp d ≤ 1 := by
      refine le_trans ?_ (eq.le.trans a1)
      exact le_mul_of_one_le_right (mul_pos a0 (exp_pos _)).le
        (one_le_exp (mul_nonneg (Nat.cast_nonneg k) d0))
    have back : a * exp d * exp (-d) = a := by
      rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    have hi : ∀ m ∈ Icc 1 R, ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m (a * exp d) x v → v x ≤ a →
        Q d k (log m) ≤ rho * x := fun m hm x hx v hv vx =>
      ih (a * exp d) (by rw [back]; exact la) (eq.le.trans a1) m hm x hx v hv (by rw [back]; exact vx)
    have low : Q d k (log m) ≤ rho * x := by
      refine ih a al (le_trans ?_ a1) m hm x hx v hv vx
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) a0.le
      push_cast; nlinarith
    have g0 : ∀ z, 0 ≤ Q d k z := fun z => mul_nonneg (by linarith)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => F_nonneg _ _))
    have st := cascade_step hP hr hR lam0 e0 e1 rpos d0 la B1 hm (Q_cont d k) g0 hi hx hv x
      (right_mem_Icc.mpr hx.1)
    have e : (∫ w in (0:ℝ)..(max (log m - d) 0), min (rho * x) (Q d k (log m - d - w)) * exp (-w))
        = ∫ w in (0:ℝ)..(max (log m - d) 0), Q d k (log m - d - w) * exp (-w) := by
      refine integral_congr fun w hw => ?_
      rw [uIcc_of_le (le_max_right _ _)] at hw
      have : Q d k (log m - d - w) ≤ rho * x :=
        (Q_mono d0 k (by linarith [hw.1])).trans low
      simp only [min_eq_right this]
    rw [e] at st
    rw [Q_rec d0]
    set J := ∫ w in (0:ℝ)..(max (log m - d) 0), Q d k (log m - d - w) * exp (-w)
    have : a * (1 - exp (-d)) ≤ a * (rho * x - J) := by nlinarith
    have := le_of_mul_le_mul_left this a0
    linarith

/-- The cascade bound. -/
theorem cascade_bound (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho) (hR : 1 ≤ R)
    (lam0 : 0 < lam) (lam1 : lam ≤ 1) (e0 : 0 < eps) (e1 : eps < 1) {n : ℕ} (n1 : 1 ≤ n)
    {d : ℝ} (hd : d = log (1/lam) / n) (ed : eps ≤ exp (-d)) :
    1 - eps + (1 - exp (-d)) * ∑ i ∈ Finset.range n, F i (log R - (i+1) * d) ≤ rho := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hM := masses_Icc hR
  have RI : R ∈ Icc 1 R := ⟨hR, le_rfl⟩
  have k0 : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have d0 : 0 ≤ d := hd ▸ div_nonneg (log_nonneg (by rw [le_div_iff₀ lam0]; linarith)) k0.le
  have top : lam * exp (((k+1 : ℕ) : ℝ) * d) = 1 := by
    rw [hd, mul_div_cancel₀ _ k0.ne', exp_log (by positivity)]; field_simp
  have eq : lam * exp d * exp (k * d) = 1 := by
    rw [mul_assoc, ← exp_add, ← top]; push_cast; ring_nf
  have B1 : lam * exp d ≤ 1 := by
    refine le_trans ?_ eq.le
    exact le_mul_of_one_le_right (mul_pos lam0 (exp_pos _)).le
      (one_le_exp (mul_nonneg (Nat.cast_nonneg k) d0))
  have back : lam * exp d * exp (-d) = lam := by
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have lI : lam ∈ Icc lam 1 := ⟨le_rfl, lam1⟩
  have rpos : 0 < rho := (follow hM hP.toS hr lam0 e0 e1 RI lI (d := eps * lam)
    (mul_pos e0 lam0) le_rfl).1
  have IH : ∀ m ∈ Icc 1 R, ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m (lam * exp d) x v → v x ≤ lam →
      Q d k (log m) ≤ rho * x := fun m hm x hx v hv vx =>
    cascade_levels hP hr hR lam0 e0 e1 rpos d0 k (lam * exp d) (by rw [back]) eq.le m hm x hx v hv
      (by rw [back]; exact vx)
  have σrho : Q d k (log R) ≤ rho := by
    have BI : lam * exp d ∈ Icc lam 1 := ⟨le_mul_of_one_le_right lam0.le (one_le_exp d0), B1⟩
    obtain ⟨_, y, hy, v, mv, vy, _, _⟩ := follow hM hP.toS hr lam0 e0 e1 RI BI (d := eps * lam)
      (mul_pos e0 lam0) le_rfl
    have : v y ≤ lam := by
      refine vy.trans ?_
      have := mul_le_mul_of_nonneg_right ed (mul_pos lam0 (exp_pos d)).le
      rw [mul_comm (exp (-d)), back] at this
      exact this
    exact (IH R RI y hy v mv this).trans (mul_le_of_le_one_right rpos.le hy.2)
  have g0 : ∀ z, 0 ≤ Q d k z := by
    intro z
    have : exp (-d) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    exact mul_nonneg (by linarith)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => F_nonneg _ _))
  obtain ⟨_, y, hy, v, mv, vy, _, _⟩ := follow hM hP.toS hr lam0 e0 e1 RI lI (d := eps * lam)
    (mul_pos e0 lam0) le_rfl
  have st := cascade_step hP hr hR lam0 e0 e1 rpos d0 le_rfl B1 RI (Q_cont d k) g0 IH hy mv y
    (right_mem_Icc.mpr hy.1)
  set W := max (log R - d) 0 with hW
  have W0 : 0 ≤ W := le_max_right _ _
  have c : ∀ t : ℝ, Continuous fun w => min t (Q d k (log R - d - w)) * exp (-w) := by
    intro t; have := Q_cont d k; fun_prop
  have cQ : Continuous fun w => Q d k (log R - d - w) * exp (-w) := by
    have := Q_cont d k; fun_prop
  have ce : Continuous fun w : ℝ => exp (-w) := by fun_prop
  have e : (∫ w in (0:ℝ)..W, Q d k (log R - d - w) * exp (-w))
      ≤ (∫ w in (0:ℝ)..W, min (rho * y) (Q d k (log R - d - w)) * exp (-w))
        + (rho - rho * y) := by
    have le1 : (∫ w in (0:ℝ)..W, exp (-w)) ≤ 1 := by
      rw [integral_comp_neg (fun w => exp w), integral_exp, neg_zero, exp_zero]
      linarith [exp_pos (-W)]
    have gap : 0 ≤ rho - rho * y := by
      have := mul_le_of_le_one_right rpos.le hy.2; linarith
    have m1 : (∫ w in (0:ℝ)..W, Q d k (log R - d - w) * exp (-w))
        ≤ ∫ w in (0:ℝ)..W, (min (rho * y) (Q d k (log R - d - w)) * exp (-w)
          + (rho - rho * y) * exp (-w)) := by
      refine integral_mono_on W0 (cQ.intervalIntegrable _ _)
        (((c _).add (ce.const_mul _)).intervalIntegrable _ _) fun w hw => ?_
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have : Q d k (log R - d - w) ≤ rho := (Q_mono d0 k (by linarith [hw.1])).trans σrho
      rcases le_total (rho * y) (Q d k (log R - d - w)) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    rw [intervalIntegral.integral_add ((c _).intervalIntegrable _ _)
      ((ce.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at m1
    have := mul_le_mul_of_nonneg_left le1 gap
    linarith
  have h1 : lam * (1 - eps) ≤ lam * (rho * y
      - ∫ w in (0:ℝ)..W, min (rho * y) (Q d k (log R - d - w)) * exp (-w)) := by
    refine le_trans ?_ st
    have : lam * (1 - eps) = lam - eps * lam := by ring
    rw [this]; linarith
  have h2 := le_of_mul_le_mul_left h1 lam0
  have h3 := Q_rec d0 k (log R)
  rw [← hW] at h3
  have h4 : Q d (k+1) (log R) = (1 - exp (-d))
      + (1 - exp (-d)) * ∑ i ∈ Finset.range (k+1), F i (log R - (i+1) * d) := by
    unfold Q; ring
  linarith

lemma F_succ_le (i : ℕ) (y : ℝ) : F (i+1) y ≤ F i y := by
  have c : Continuous fun w => F i (y - w) * exp (-w) := by
    have := F_cont i; fun_prop
  have ce : Continuous fun w : ℝ => exp (-w) := by fun_prop
  have h1 : F (i+1) y ≤ ∫ w in (0:ℝ)..(max y 0), F i y * exp (-w) := by
    refine integral_mono_on (le_max_right _ _) (c.intervalIntegrable _ _)
      ((ce.const_mul _).intervalIntegrable _ _) fun w hw => ?_
    exact mul_le_mul_of_nonneg_right (F_mono i (by linarith [hw.1])) (exp_pos _).le
  rw [intervalIntegral.integral_const_mul, integral_comp_neg (fun w => exp w), integral_exp,
    neg_zero, exp_zero] at h1
  exact h1.trans (mul_le_of_le_one_right (F_nonneg i y) (by linarith [exp_pos (-(max y 0))]))

/-- Second form of the cascade bound. -/
theorem cascade_bound_simple (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho)
    (hR : 1 ≤ R) (lam0 : 0 < lam) (lam1 : lam ≤ 1) (e0 : 0 < eps) (e1 : eps < 1) {n : ℕ}
    (n1 : 1 ≤ n) {d : ℝ} (hd : d = log (1/lam) / n) (ed : eps ≤ exp (-d)) :
    1 - eps + n * (1 - exp (-d)) * F (n-1) (log R - log (1/lam)) ≤ rho := by
  have h := cascade_bound hP hr hR lam0 lam1 e0 e1 n1 hd ed
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have d0 : 0 ≤ d := hd ▸ div_nonneg (log_nonneg (by rw [le_div_iff₀ lam0]; linarith)) n0.le
  have nd : (n:ℝ) * d = log (1/lam) := by rw [hd, mul_div_cancel₀ _ n0.ne']
  have g : 0 ≤ 1 - exp (-d) := by
    have : exp (-d) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
    linarith
  have term : ∀ i ∈ Finset.range n,
      F (n-1) (log R - log (1/lam)) ≤ F i (log R - (i+1) * d) := by
    intro i hi
    have il : i < n := Finset.mem_range.mp hi
    have anti : Antitone fun j => F j (log R - log (1/lam)) :=
      antitone_nat_of_succ_le fun j => F_succ_le j _
    refine (anti (show i ≤ n-1 by omega)).trans (F_mono i ?_)
    have : ((i:ℝ)+1) * d ≤ (n:ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast il) d0
    linarith
  have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum term) g
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

end ImpactCore
