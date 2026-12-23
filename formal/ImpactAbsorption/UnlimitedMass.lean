import ImpactAbsorption.PoweredDevice
import ImpactAbsorption.SlidingRoof

/-!
# Unlimited mass range

A chain argument over geometric speed levels, with masses `[1, R]`.
-/

namespace ImpactCore

open Real Set Filter Topology

variable {R lam eps rho : ℝ} {Phi : ℝ → ℝ → ℝ}

/-- One link of the chain. `t = ` motion of `(m,1)` is a barrier for the motion `p` of `(Mh,a)`,
`m = th * a * Mh`. -/
lemma chain_step (hP : Admissible Phi) (hr : HasRatio (Icc 1 R) lam eps Phi rho) (hR : 1 ≤ R)
    (lam0 : 0 < lam) (lam1 : lam ≤ 1) (e0 : 0 < eps) (e1 : eps < 1)
    {m Mh a b th S C d y : ℝ} (hm : m ∈ Icc 1 R) (hMh : Mh ∈ Icc 1 R) (ha : a ∈ Icc lam 1)
    (th0 : 0 < th) (th1 : th ≤ 1) (mh : m = th * a * Mh) (mM : m ≤ Mh) (rC : rho ≤ C)
    (thC : th * C < 1 - b / a) (S0 : S ≤ C)
    (IH : ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi m 1 x v → v x ≤ a → S ≤ rho * x)
    (d0 : 0 < d) (dle : d ≤ eps * lam) {p : ℝ → ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (hp : Motion Phi Mh a y p) :
    ∀ x ∈ Icc 0 y, p x ≤ b → 1 - b / a + (1 - th) * S ≤ rho * x := by
  have hM := masses_Icc hR
  have hS := hP.toS
  have a0 : 0 < a := lam0.trans_le ha.1
  have m0 : 0 < m := lt_of_lt_of_le one_pos hm.1
  have Mh0 : 0 < Mh := lt_of_lt_of_le one_pos hMh.1
  have oneI : (1:ℝ) ∈ Icc lam 1 := ⟨lam1, le_rfl⟩
  have rpos : 0 < rho :=
    (follow hM hS hr lam0 e0 e1 hm oneI d0 dle).1
  -- the barrier
  have dle1 : d ≤ eps * lam := dle
  obtain ⟨_, y', hy', t, mt, _, tend, _⟩ := follow hM hS hr lam0 e0 e1 hm oneI d0 dle1
  have da : d < a := dle.trans_lt ((mul_lt_of_lt_one_left lam0 e1).trans_le ha.1)
  have tc : ContinuousOn t (Icc 0 y') := fun s hs => (mt.ode s hs).continuousWithinAt
  have sub' : Icc 0 y' ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy'.2
  -- X = first time the barrier is at level a (or 1)
  have : ∃ X ∈ Icc (0:ℝ) y', (∀ s ∈ Icc 0 X, a ≤ t s) ∧ ((S ≤ rho * X ∧ t X = a) ∨ X = 1) := by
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
      rcases eq_or_lt_of_le ha.2 with a1 | a1
      · -- a = 1: the barrier starts at level a
        have z0 : (0:ℝ) ∈ Z := ⟨left_mem_Icc.mpr hy'.1, by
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
    refine ⟨X, XZ.1, fun s hs => ?_, Or.inl ⟨?_, tX⟩⟩
    · rcases eq_or_lt_of_le hs.2 with e | lt
      · rw [e, tX]
      · exact (before s ⟨hs.1, lt⟩).le
    · have s1 : Icc 0 X ⊆ Icc 0 y' := Icc_subset_Icc_right XZ.1.2
      exact IH X (sub' XZ.1) t ⟨mt.init, fun s hs => mt.pos s (s1 hs),
        fun s hs => (mt.ode s (s1 hs)).mono s1⟩ tX.le
  obtain ⟨X, hX, above, hend⟩ := this
  have pc : ContinuousOn p (Icc 0 y) := fun s hs => (hp.ode s hs).continuousWithinAt
  have sub : Icc 0 y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hy.2
  have plim : ∀ s ∈ Icc 0 y, Phi s (p s) ≤ rho * Mh * a := by
    intro s hs
    have s1 : Icc 0 s ⊆ Icc 0 y := Icc_subset_Icc_right hs.2
    exact hr.limit Mh hMh a ha s (sub hs) p ⟨hp.init, fun x hx => hp.pos x (s1 hx),
      fun x hx => (hp.ode x (s1 hx)).mono s1⟩
  have panti : AntitoneOn p (Icc 0 y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) pc
      (fun x hx => (hp.ode x (interior_subset hx)).mono interior_subset) (fun x hx => ?_)
    have xI := interior_subset hx
    exact neg_nonpos.mpr (div_nonneg (hP.nonneg x (sub xI) _ (hp.pos x xI)) Mh0.le)
  have ple : ∀ s ∈ Icc 0 y, p s ≤ a := fun s hs =>
    hp.init ▸ panti (left_mem_Icc.mpr hy.1) hs hs.1
  -- under the barrier the force is at most rho * m
  have under : ∀ x ∈ Icc 0 y, x ≤ X → Phi x (p x) ≤ rho * m := by
    intro x hx xX
    have x1 := sub hx
    have px := hp.pos x hx
    have pxa := ple x hx
    have xy' : Icc 0 x ⊆ Icc 0 y' := Icc_subset_Icc_right (xX.trans hX.2)
    have xy : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right hx.2
    have tge : ∀ s ∈ Icc 0 x, a ≤ t s := fun s hs => above s ⟨hs.1, hs.2.trans xX⟩
    have t1 : ∀ s ∈ Icc 0 x, t s ≤ 1 := by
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
      (t0 := x) (β := t) px (pxa.trans ha.2) x1.2 xx hm.1 (tc.mono xy')
      (fun s hs => ⟨pxa.trans (tge s hs), t1 s hs⟩)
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
    have w01 : w 0 ≤ 1 := (wle 0 i0).trans (t1 0 i0)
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
        have wI : w s ∈ Icc (p x) 1 := ⟨wge s sx, (wle s sx).trans (t1 s sx)⟩
        have pI : p s ∈ Icc (p x) 1 := ⟨(wge s sx).trans lt.le, (ple s (xy sx)).trans ha.2⟩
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
    have lim := hr.limit m hm (w 0) ⟨ha.1.trans w0a, w01⟩ x x1 w mw
    rw [wx] at lim
    exact lim.trans (mul_le_of_le_one_right (mul_nonneg rpos.le m0.le) w01)
  -- conclusion
  intro x hx px
  have x1 := sub hx
  have slow : ∀ z ∈ Icc 0 y, z ≤ X → a - rho * th * a * z ≤ p z := by
    intro z hz zX
    have zy : Icc 0 z ⊆ Icc 0 y := Icc_subset_Icc_right hz.2
    have mon : MonotoneOn (fun s => p s + rho * th * a * s) (Icc 0 z) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((pc.mono zy).add (continuousOn_const.mul continuousOn_id))
        (f' := fun s => -(Phi s (p s) / Mh) + rho * th * a * 1)
        (fun s hs => (((hp.ode s (zy (interior_subset hs))).mono zy).add
          (((hasDerivAt_id s).const_mul (rho * th * a)).hasDerivWithinAt)).mono interior_subset)
        (fun s hs => ?_)
      have sI := interior_subset hs
      have u := under s (zy sI) (sI.2.trans zX)
      have : Phi s (p s) / Mh ≤ rho * th * a := by
        rw [div_le_iff₀ Mh0]; refine u.trans_eq ?_; rw [mh]; ring
      linarith
    have := mon (left_mem_Icc.mpr hz.1) (right_mem_Icc.mpr hz.1) hz.1
    simpa [hp.init] using this
  have key : ∀ q : ℝ, 0 ≤ q → q ≤ C → p x ≤ b → a - rho * th * a * x ≤ p x → x ≤ q / rho →
      q ≤ C → rho * x ≤ q → False := by
    intro q _ qC pb h1 _ _ h2
    have : th * (rho * x) ≤ th * C := mul_le_mul_of_nonneg_left (h2.trans qC) th0.le
    have h3 : th * (rho * x) < 1 - b / a := this.trans_lt thC
    have h4 := mul_lt_mul_of_pos_left h3 a0
    have h5 : a * (1 - b / a) = a - b := by field_simp
    nlinarith
  have xX : X < x := by
    by_contra hn
    push Not at hn
    have s := slow x hx hn
    have rx : rho * x ≤ C := (mul_le_of_le_one_right rpos.le x1.2).trans rC
    exact key (rho * x) (mul_nonneg rpos.le x1.1) rx px s
      (by rw [mul_div_cancel_left₀ _ rpos.ne']) rx le_rfl
  have Xy : X ∈ Icc 0 y := ⟨hX.1, xX.le.trans hx.2⟩
  have X1 : X < 1 := xX.trans_le x1.2
  obtain ⟨SX, _⟩ : S ≤ rho * X ∧ t X = a := by
    rcases hend with h | h
    · exact h
    · exact absurd h X1.ne
  have sX := slow X Xy le_rfl
  have after : p X + rho * a * X ≤ p x + rho * a * x := by
    have Xx : Icc X x ⊆ Icc 0 y := Icc_subset_Icc hX.1 hx.2
    have mon : MonotoneOn (fun s => p s + rho * a * s) (Icc X x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        ((pc.mono Xx).add (continuousOn_const.mul continuousOn_id))
        (f' := fun s => -(Phi s (p s) / Mh) + rho * a * 1)
        (fun s hs => (((hp.ode s (Xx (interior_subset hs))).mono Xx).add
          (((hasDerivAt_id s).const_mul (rho * a)).hasDerivWithinAt)).mono interior_subset)
        (fun s hs => ?_)
      have u := plim s (Xx (interior_subset hs))
      have : Phi s (p s) / Mh ≤ rho * a := by
        rw [div_le_iff₀ Mh0]; linarith
      linarith
    exact mon (left_mem_Icc.mpr xX.le) (right_mem_Icc.mpr xX.le) xX.le
  have h1 : a - b ≤ a * (rho * x - (1 - th) * (rho * X)) := by nlinarith
  have h2 : a * (1 - b / a) = a - b := by field_simp
  have h3 : 1 - b / a ≤ rho * x - (1 - th) * (rho * X) :=
    le_of_mul_le_mul_left (h2 ▸ h1) a0
  have := mul_le_mul_of_nonneg_left SX (show 0 ≤ 1 - th by linarith)
  linarith

/-- Lower bound for all large mass ranges. -/
theorem unlimited_mass_lower_bound {lam eps eta : ℝ} (lam0 : 0 < lam) (lam1 : lam < 1) (e0 : 0 < eps)
    (e1 : eps < 1) (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R → ∀ Phi rho, Admissible Phi → HasRatio (Icc 1 R) lam eps Phi rho →
      1 + log (1/lam) - eps - eta ≤ rho := by
  set L := log (1/lam) with hL
  have L0 : 0 < L := log_pos (by rw [lt_div_iff₀ lam0]; linarith)
  set C := 1 + L with hC
  have C0 : 0 < C := by rw [hC]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * L^2 / eta) 1)
  have n1r : (1:ℝ) < n := (le_max_right _ _).trans_lt hn
  have n0 : (0:ℝ) < n := by linarith
  have n1 : 1 ≤ n := by exact_mod_cast n1r.le
  have nL : L^2 / n ≤ eta / 2 := by
    have := (le_max_left _ _).trans_lt hn
    rw [div_lt_iff₀ eta0] at this
    rw [div_le_iff₀ n0]; nlinarith
  set q := exp (-(L / n)) with hq
  have q0 : 0 < q := exp_pos _
  have q1 : q < 1 := by
    rw [hq, ← exp_zero]; exact exp_lt_exp.mpr (neg_lt_zero.mpr (div_pos L0 n0))
  have qn : q ^ n = lam := by
    rw [hq, ← exp_nat_mul]
    have : (n:ℝ) * -(L / n) = -L := by field_simp
    rw [this, hL, one_div, log_inv, neg_neg, exp_log lam0]
  set th := min (min ((1 - q) / (2 * C)) ((1 - eps) / (2 * C)))
    (min 1 (eta / (2 * ((n + 1) * L)))) with hth
  have th0 : 0 < th := by
    have : 0 < 1 - q := by linarith
    have : 0 < 1 - eps := by linarith
    have : (0:ℝ) < (n:ℝ) + 1 := by linarith
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
  have th1 : th ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have thCq : th * C < 1 - q := by
    have a : th ≤ (1 - q) / (2 * C) := (min_le_left _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_right a C0.le
    have e : (1 - q) / (2 * C) * C = (1 - q) / 2 := by field_simp
    linarith
  have thCe : th * C < 1 - eps := by
    have a : th ≤ (1 - eps) / (2 * C) := (min_le_left _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_right a C0.le
    have e : (1 - eps) / (2 * C) * C = (1 - eps) / 2 := by field_simp
    linarith
  have thL : (n + 1) * L * th ≤ eta / 2 := by
    have a : th ≤ eta / (2 * ((n + 1) * L)) := (min_le_right _ _).trans (min_le_right _ _)
    have p : (0:ℝ) < (n + 1) * L := mul_pos (by linarith) L0
    have := mul_le_mul_of_nonneg_left a p.le
    have e : (n + 1) * L * (eta / (2 * ((n + 1) * L))) = eta / 2 := by field_simp
    linarith
  -- masses and stroke bounds
  let mu : ℕ → ℝ := fun k => Nat.rec 1 (fun i m => m / (th * q ^ (i+1))) k
  have mu0 : mu 0 = 1 := rfl
  have muS : ∀ k, mu (k+1) = mu k / (th * q ^ (k+1)) := fun k => rfl
  have pw : ∀ k : ℕ, 0 < th * q ^ k ∧ th * q ^ k ≤ 1 := fun k =>
    ⟨mul_pos th0 (pow_pos q0 _), mul_le_one₀ th1 (pow_nonneg q0.le _) (pow_le_one₀ q0.le q1.le)⟩
  have mu1 : ∀ k, 1 ≤ mu k := by
    intro k
    induction k with
    | zero => exact le_of_eq mu0.symm
    | succ k ih =>
      rw [muS, le_div_iff₀ (pw _).1, one_mul]; exact (pw _).2.trans ih
  have mumono : Monotone mu := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    rw [muS, le_div_iff₀ (pw _).1]
    exact mul_le_of_le_one_right (le_trans zero_le_one (mu1 k)) (pw _).2
  let S : ℕ → ℝ := fun k => Nat.rec 0 (fun _ s => (1 - q) + (1 - th) * s) k
  have S0' : S 0 = 0 := rfl
  have SS : ∀ k, S (k+1) = (1 - q) + (1 - th) * S k := fun k => rfl
  have nq : (n:ℝ) * (1 - q) ≤ L := by
    have := add_one_le_exp (-(L / n))
    rw [← hq] at this
    have h : 1 - q ≤ L / n := by linarith
    have := mul_le_mul_of_nonneg_left h n0.le
    rwa [mul_div_cancel₀ _ n0.ne'] at this
  have Sup : ∀ k, 0 ≤ S k ∧ S k ≤ k * (1 - q) := by
    intro k
    induction k with
    | zero => simp [S0']
    | succ k ih =>
      have a : 0 ≤ (1 - th) * S k := mul_nonneg (by linarith) ih.1
      have b : (1 - th) * S k ≤ S k := mul_le_of_le_one_left ih.1 (by linarith)
      rw [SS]; push_cast
      exact ⟨by linarith, by linarith [ih.2]⟩
  have SleL : ∀ k ≤ n, S k ≤ L := fun k hk =>
    (Sup k).2.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)).trans nq)
  have Slow : ∀ k ≤ n, (k:ℝ) * (1 - q) - k * (L * th) ≤ S k := by
    intro k
    induction k with
    | zero => simp [S0']
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have a : th * S k ≤ L * th := by
        rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (SleL k (by omega)) th0.le
      rw [SS]; push_cast; linarith
  refine ⟨mu n, fun R hR Phi rho hP hr => ?_⟩
  have R1 : 1 ≤ R := (mu1 n).trans hR
  have hM := masses_Icc R1
  have muI : ∀ k ≤ n, mu k ∈ Icc 1 R := fun k hk => ⟨mu1 k, (mumono hk).trans hR⟩
  rcases le_or_gt C rho with big | small
  · rw [hC] at big; linarith
  set d := eps * lam with hd
  have d0 : 0 < d := mul_pos e0 lam0
  have lev : ∀ k ≤ n, q ^ k ∈ Icc lam 1 := fun k hk =>
    ⟨qn ▸ pow_le_pow_of_le_one q0.le q1.le hk, pow_le_one₀ q0.le q1.le⟩
  have oneI : (1:ℝ) ∈ Icc lam 1 := ⟨lam1.le, le_rfl⟩
  -- induction along the chain
  have chain : ∀ k, k + 1 ≤ n → ∀ x ∈ Icc (0:ℝ) 1, ∀ v, Motion Phi (mu k) 1 x v →
      v x ≤ q ^ (k+1) → S (k+1) ≤ rho * x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx v mv vx
      have vc : ContinuousOn v (Icc 0 x) := fun s hs => (mv.ode s hs).continuousWithinAt
      have mon : MonotoneOn (fun s => v s + rho * s) (Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (vc.add (continuousOn_const.mul continuousOn_id))
          (f' := fun s => -(Phi s (v s) / mu 0) + rho * 1)
          (fun s hs => ((mv.ode s (interior_subset hs)).add
            (((hasDerivAt_id s).const_mul rho).hasDerivWithinAt)).mono interior_subset)
          (fun s hs => ?_)
        have sI := interior_subset hs
        have s1 : Icc 0 s ⊆ Icc 0 x := Icc_subset_Icc_right sI.2
        have u := hr.limit (mu 0) (muI 0 (by omega)) 1 oneI s ⟨sI.1, sI.2.trans hx.2⟩ v
          ⟨mv.init, fun z hz => mv.pos z (s1 hz), fun z hz => (mv.ode z (s1 hz)).mono s1⟩
        rw [mu0] at u ⊢
        rw [div_one]; linarith
      have := mon (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
      simp only [mv.init, mul_zero, add_zero] at this
      rw [pow_one] at vx
      rw [SS, S0', mul_zero, add_zero]; linarith
    | succ k ih =>
      intro hk x hx v mv vx
      set a := q ^ (k+1) with ha
      have aI := lev (k+1) (by omega)
      have a0 : 0 < a := pow_pos q0 _
      have a1 : a < 1 := pow_lt_one₀ q0.le q1 (by omega)
      have Mh := muI (k+1) (by omega)
      obtain ⟨_, y, hy, p, mp, _, pend, _⟩ :=
        follow hM hP.toS hr lam0 e0 e1 Mh aI d0 le_rfl
      have step := chain_step (b := q * a) (C := C) (S := S (k+1)) (d := d) hP hr R1 lam0 lam1.le
        e0 e1 (muI k (by omega)) Mh aI th0 th1
        (by rw [muS]; have := (pw (k+1)).1.ne'; rw [← ha] at this ⊢; field_simp)
        (mumono (Nat.le_succ k)) small.le
        (by rwa [mul_div_cancel_right₀ q a0.ne'])
        ((SleL (k+1) (by omega)).trans (by rw [hC]; linarith))
        (ih (by omega)) d0 le_rfl hy mp
      have e : 1 - q * a / a = 1 - q := by rw [mul_div_cancel_right₀ q a0.ne']
      rw [e] at step
      have pq : v x ≤ q * a := by
        have : q ^ (k + 1 + 1) = q * a := by rw [ha, pow_succ']
        rwa [this] at vx
      have dq : d ≤ q * a := by
        have h1 : lam ≤ q * a := by
          have := (lev (k+2) (by omega)).1
          rwa [show k + 2 = (k+1) + 1 from rfl, pow_succ'] at this
        exact (mul_le_of_le_one_left lam0.le e1.le).trans h1
      rw [SS (k+1)]
      have rpos : 0 < rho := (follow hM hP.toS hr lam0 e0 e1 Mh aI d0 le_rfl).1
      rcases le_or_gt x y with xy | yx
      · have px : p x ≤ q * a := by
          refine le_trans ?_ pq
          by_contra hn
          push Not at hn
          have s1 : Icc 0 x ⊆ Icc 0 y := Icc_subset_Icc_right xy
          have := order_back hP.toS hx mv
            (⟨mp.init, fun s hs => mp.pos s (s1 hs), fun s hs => (mp.ode s (s1 hs)).mono s1⟩ :
              Motion Phi (mu (k+1)) a x p) hn.le
          linarith
        exact step x ⟨hx.1, xy⟩ px
      · have py : p y ≤ q * a := by
          rcases pend with e' | e'
          · linarith [hx.2]
          · rw [e']; exact dq
        exact (step y (right_mem_Icc.mpr hy.1) py).trans
          (mul_le_mul_of_nonneg_left yx.le rpos.le)
  -- last link: stop the body (mu n, lam)
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have lamI : lam ∈ Icc lam 1 := ⟨le_rfl, lam1.le⟩
  have Mh := muI n le_rfl
  obtain ⟨rpos, y, hy, p, mp, pstop, _, _⟩ := follow hM hP.toS hr lam0 e0 e1 Mh lamI d0 le_rfl
  have step := chain_step (b := eps * lam) (C := C) (S := S n) (d := d) hP hr R1 lam0 lam1.le
    e0 e1 (muI j (by omega)) Mh lamI th0 th1
    (by
      have : mu n = mu j / (th * lam) := by rw [hj, muS, ← hj, qn]
      rw [this]; have := th0.ne'; have := lam0.ne'; field_simp)
    (mumono (by omega : j ≤ n)) small.le
    (by rwa [mul_div_cancel_right₀ eps lam0.ne'])
    ((SleL n le_rfl).trans (by rw [hC]; linarith))
    (by
      intro x hx v mv vx
      have := chain j (by omega) x hx v mv (by rw [← hj, qn]; exact vx)
      rwa [← hj] at this) d0 le_rfl hy mp
  have fin := step y (right_mem_Icc.mpr hy.1) pstop
  rw [mul_div_cancel_right₀ eps lam0.ne'] at fin
  have up : rho * y ≤ rho := mul_le_of_le_one_right rpos.le hy.2
  -- arithmetic
  have s1 := Slow n le_rfl
  have s2 : th * S n ≤ L * th := by
    rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (SleL n le_rfl) th0.le
  have s3 : L - L^2 / n ≤ n * (1 - q) := by
    have h1 := add_one_le_exp (L / n)
    have h2 : q * (L / n + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 q0.le
      have e : q * exp (L / n) = 1 := by rw [hq, ← exp_add, neg_add_cancel, exp_zero]
      linarith
    have h3 : q * (L + n) ≤ n := by
      have := mul_le_mul_of_nonneg_left h2 n0.le
      have e : (n:ℝ) * (q * (L / n + 1)) = q * (L + n) := by field_simp
      linarith
    have h4 : (L - L^2 / n) * (L + n) ≤ n * (1 - q) * (L + n) := by
      have e : (L - L^2 / n) * (L + n) = n * L - L^3 / n := by field_simp; ring
      have : 0 ≤ L^3 / n := by positivity
      have := mul_le_mul_of_nonneg_left h3 n0.le
      nlinarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have s4 : (n:ℝ) * (L * th) + L * th = (n + 1) * L * th := by ring
  linarith

/-- For all large `R` every achievable ratio is at least `1 + log (1/lam) - eps - eta`, and `1 + log (1/lam) - e` is
achievable for `0 < e < eps`. -/
theorem unlimited_mass_price {lam eps eta : ℝ} (lam0 : 0 < lam) (lam1 : lam < 1) (e0 : 0 < eps)
    (e1 : eps < 1) (eta0 : 0 < eta) :
    ∃ R0 : ℝ, ∀ R, R0 ≤ R →
      (∀ rho ∈ {rho | ∃ Phi, Admissible Phi ∧ HasRatio (Icc 1 R) lam eps Phi rho},
        1 + log (1/lam) - eps - eta ≤ rho) ∧
      (∀ e, 0 < e → e < eps → 1 + log (1/lam) - e ∈
        {rho | ∃ Phi, Admissible Phi ∧ HasRatio (Icc 1 R) lam eps Phi rho}) := by
  obtain ⟨R0, h⟩ := unlimited_mass_lower_bound lam0 lam1 e0 e1 eta0
  refine ⟨max R0 1, fun R hR => ⟨fun rho ⟨Phi, a, r⟩ => h R ((le_max_left _ _).trans hR) Phi rho a r,
    fun e he ee => ?_⟩⟩
  have R1 : 1 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨Phi, a, r, _⟩ := roof_attains (masses_Icc R1) lam0 lam1.le he ee e1.le
  exact ⟨Phi, a, r⟩

end ImpactCore
