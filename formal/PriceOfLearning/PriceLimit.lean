import Mathlib

/-!
# From non-asymptotic bounds to the sharp limit (conditional)

The analytic step only: the probabilistic lower bound (`LowerHyp`) and the upper bound of a controller are
hypotheses. Nothing about processes or probability is proved here. `J0` is real-valued, so the case of a divergent
information integral is not covered.
-/

open Set Filter Real Topology

namespace PriceLimit

variable (k J0 : ℝ → ℝ) (se : ℝ)

/-- Running supremum of the demand. -/
noncomputable def K (s : ℝ) : ℝ := sSup (k '' Icc 0 s)

/-- The price. -/
noncomputable def kappa : ℝ :=
  sInf (insert (K k se) {x | ∃ s ∈ Ioo 0 se, 0 < J0 s ∧ x = max (K k s) (1 / J0 s)})

/-- The non-asymptotic supremum at slack `η`. -/
noncomputable def A (η : ℝ) : ℝ := sSup {x | ∃ s ∈ Ico 0 se, k s * J0 s < 1 - η ∧ x = k s}

variable (hse : 0 < se) (hk : ContinuousOn k (Icc 0 se)) (hk0 : k 0 = 0)
  (hknn : ∀ s ∈ Icc 0 se, 0 ≤ k s)
  (hJm : MonotoneOn J0 (Icc 0 se)) (hJnn : ∀ s ∈ Icc 0 se, 0 ≤ J0 s)

include hk in
lemma bdd {s : ℝ} (hs : s ≤ se) : BddAbove (k '' Icc 0 s) :=
  (isCompact_Icc.image_of_continuousOn (hk.mono (Icc_subset_Icc_right hs))).bddAbove

include hk in
lemma le_K {r s : ℝ} (hr : r ∈ Icc 0 s) (hs : s ≤ se) : k r ≤ K k s :=
  le_csSup (bdd k se hk hs) (mem_image_of_mem k hr)

include hse hk hknn hJnn in
lemma kappa_bdd : BddBelow
    (insert (K k se) {x | ∃ s ∈ Ioo 0 se, 0 < J0 s ∧ x = max (K k s) (1 / J0 s)}) := by
  refine ⟨0, fun x hx => ?_⟩
  have h0 : (0:ℝ) ∈ Icc 0 se := ⟨le_rfl, hse.le⟩
  rcases mem_insert_iff.1 hx with rfl | ⟨s, hs, hJ, rfl⟩
  · exact (hknn 0 h0).trans (le_K k se hk h0 le_rfl)
  · exact le_trans (by positivity) (le_max_right _ _)

include hse hk hk0 hknn hJm hJnn in
/-- Every feasible demand is at most the price. -/
lemma A_le_kappa {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) : A k J0 se η ≤ kappa k J0 se := by
  have h0 : (0:ℝ) ∈ Ico 0 se := ⟨le_rfl, hse⟩
  refine csSup_le ⟨k 0, 0, h0, by rw [hk0]; linarith, rfl⟩ ?_
  rintro x ⟨s, hs, hsJ, rfl⟩
  have hs' : s ∈ Icc 0 se := Ico_subset_Icc_self hs
  refine le_csInf (insert_nonempty _ _) (fun y hy => ?_)
  rcases mem_insert_iff.1 hy with rfl | ⟨r, hr, hJr, rfl⟩
  · exact le_K k se hk hs' le_rfl
  rcases le_or_gt s r with h | h
  · exact le_max_of_le_left (le_K k se hk ⟨hs.1, h⟩ hr.2.le)
  · refine le_max_of_le_right ((le_div_iff₀ hJr).2 ?_)
    have hmono : J0 r ≤ J0 s := hJm (Ioo_subset_Icc_self hr) hs' h.le
    have := mul_le_mul_of_nonneg_left hmono (hknn s hs')
    linarith

include hse hk hk0 hknn hJnn in
/-- **Key step.** Every value below the price is beaten by a feasible dose with some slack. -/
lemma exists_feasible {a : ℝ} (ha : a < kappa k J0 se) :
    ∃ η ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ico 0 se, a < k s ∧ k s * J0 s < 1 - η := by
  rcases lt_or_ge a 0 with h | h
  · exact ⟨1/2, by norm_num, 0, ⟨le_rfl, hse⟩, by rw [hk0]; exact h, by rw [hk0]; norm_num⟩
  obtain ⟨b, hab, hbk⟩ := exists_between ha
  have hb0 : 0 < b := lt_of_le_of_lt h hab
  have hbK : b < K k se :=
    lt_of_lt_of_le hbk (csInf_le (kappa_bdd k J0 se hse hk hknn hJnn) (mem_insert _ _))
  obtain ⟨_, ⟨r, hr, rfl⟩, hbr⟩ :=
    exists_lt_of_lt_csSup (show (k '' Icc 0 se).Nonempty from
      ⟨k 0, mem_image_of_mem k ⟨le_rfl, hse.le⟩⟩) hbK
  -- the first dose with demand `b`
  set E := {s ∈ Icc 0 se | b ≤ k s} with hE
  have hEc : IsClosed E := isClosed_Icc.isClosed_le continuousOn_const hk
  have hEb : BddBelow E := ⟨0, fun x hx => hx.1.1⟩
  have hs1 : sInf E ∈ E := hEc.csInf_mem ⟨r, hr, hbr.le⟩ hEb
  set s1 := sInf E with hs1d
  have hs1k : k s1 = b := by
    refine le_antisymm ?_ hs1.2
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨t, ht, htk⟩ := intermediate_value_Icc hs1.1.1 (hk.mono (Icc_subset_Icc_right hs1.1.2))
      (show b ∈ Icc (k 0) (k s1) by rw [hk0]; exact ⟨hb0.le, hcon.le⟩)
    have : t ∈ E := ⟨⟨ht.1, ht.2.trans hs1.1.2⟩, htk.ge⟩
    have h1 : s1 ≤ t := csInf_le hEb this
    have : t = s1 := le_antisymm ht.2 h1
    rw [this] at htk; linarith
  have hfirst : ∀ t ∈ Icc 0 s1, k t ≤ b := by
    intro t ht
    by_contra hcon
    rw [not_le] at hcon
    have : t ∈ E := ⟨⟨ht.1, ht.2.trans hs1.1.2⟩, hcon.le⟩
    have : t = s1 := le_antisymm ht.2 (csInf_le hEb this)
    rw [this, hs1k] at hcon; exact lt_irrefl _ hcon
  have hKs1 : K k s1 = b := by
    refine le_antisymm (csSup_le ⟨k 0, mem_image_of_mem k ⟨le_rfl, hs1.1.1⟩⟩ ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hfirst t ht
    · rw [← hs1k]; exact le_K k se hk ⟨hs1.1.1, le_rfl⟩ hs1.1.2
  have hlt : s1 < se := by
    refine lt_of_le_of_ne hs1.1.2 (fun he => ?_)
    rw [← he, hKs1] at hbK; exact lt_irrefl _ hbK
  have hpos : 0 < s1 := by
    refine lt_of_le_of_ne hs1.1.1 (fun he => ?_)
    rw [← he, hk0] at hs1k; linarith
  have hbJ : b * J0 s1 < 1 := by
    rcases (hJnn s1 hs1.1).lt_or_eq with hJ | hJ
    · have h1 : kappa k J0 se ≤ max (K k s1) (1 / J0 s1) :=
        csInf_le (kappa_bdd k J0 se hse hk hknn hJnn)
          (mem_insert_of_mem _ ⟨s1, ⟨hpos, hlt⟩, hJ, rfl⟩)
      rw [hKs1] at h1
      have h2 : b < 1 / J0 s1 := by
        rcases lt_max_iff.1 (lt_of_lt_of_le hbk h1) with h3 | h3
        exacts [absurd h3 (lt_irrefl _), h3]
      exact (lt_div_iff₀ hJ).1 h2
    · rw [← hJ, mul_zero]; exact one_pos
  have hnn : 0 ≤ b * J0 s1 := mul_nonneg hb0.le (hJnn s1 hs1.1)
  refine ⟨(1 - b * J0 s1)/2, ⟨by linarith, by linarith⟩, s1, ⟨hs1.1.1, hlt⟩, by rw [hs1k]; exact hab, ?_⟩
  rw [hs1k]; linarith

include hse hk hk0 hknn hJm hJnn in
/-- **`sup{k s : s < se, k s J0 s < 1-η} → kappa`** as `η → 0+`. -/
theorem tendsto_A : Tendsto (A k J0 se) (𝓝[>] 0) (𝓝 (kappa k J0 se)) := by
  have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  swap
  · filter_upwards [h1] with η hη
    exact lt_of_le_of_lt (A_le_kappa k J0 se hse hk hk0 hknn hJm hJnn hη.1.le hη.2) ha
  obtain ⟨η0, hη0, s, hs, has, hsJ⟩ := exists_feasible k J0 se hse hk hk0 hknn hJnn ha
  have h2 : ∀ᶠ η in 𝓝[>] (0:ℝ), η < η0 := nhdsWithin_le_nhds (Iio_mem_nhds hη0.1)
  filter_upwards [h2] with η hη
  refine lt_of_lt_of_le has (le_csSup ⟨K k se, ?_⟩ ⟨s, hs, by linarith, rfl⟩)
  rintro x ⟨t, ht, _, rfl⟩
  exact le_K k se hk (Ico_subset_Icc_self ht) le_rfl

/-! ### The limit along any filter with `p → 0` and `R → ∞` jointly -/

variable {ι : Type*} (l : Filter ι) (p R V : ι → ℝ) (q : ℝ) (B : ℝ → ℝ → ℝ)

/-- Hypothesis: the non-asymptotic lower bound, with `J = J0 * log (1/p)`. -/
def LowerHyp : Prop := ∀ᶠ i in l, ∀ s ∈ Ico 0 se, ∀ c, 0 < c →
  k s * J0 s * log (1 / p i) < c → k s * (1 - B (p i) c / (1 - q)) * log (R i) ≤ V i

include hse hk hk0 hknn hJnn in
/-- **liminf V / ln R ≥ kappa.** -/
theorem liminf_bound (hp : ∀ᶠ i in l, p i ∈ Ioo (0:ℝ) 1) (hR : Tendsto R l atTop)
    (hB : ∀ η ∈ Ioo (0:ℝ) 1, Tendsto (fun i => B (p i) ((1-η) * log (1 / p i))) l (𝓝 0))
    (low : LowerHyp k J0 se l p R V q B) {a : ℝ} (ha : a < kappa k J0 se) :
    ∀ᶠ i in l, a < V i / log (R i) := by
  obtain ⟨η, hη, s, hs, has, hsJ⟩ := exists_feasible k J0 se hse hk hk0 hknn hJnn ha
  have h1 : Tendsto (fun i => k s * (1 - B (p i) ((1-η) * log (1 / p i)) / (1 - q))) l
      (𝓝 (k s * (1 - 0 / (1 - q)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub ((hB η hη).div_const _))
  rw [zero_div, sub_zero, mul_one] at h1
  have h2 : ∀ᶠ i in l, 0 < log (R i) := (tendsto_log_atTop.comp hR).eventually_gt_atTop 0
  filter_upwards [h1.eventually_const_lt has, h2, hp, low] with i hi hlR hpi hlow
  have hL : 0 < log (1 / p i) := log_pos (by rw [lt_div_iff₀ hpi.1]; linarith [hpi.2])
  have h3 := hlow s hs ((1-η) * log (1 / p i)) (mul_pos (by linarith [hη.2]) hL)
    (mul_lt_mul_of_pos_right hsJ hL)
  exact lt_of_lt_of_le hi ((le_div_iff₀ hlR).2 h3)

include hse hk hk0 hknn hJnn in
/-- `V / log R → kappa`, given also the upper bound as a hypothesis. -/
theorem tendsto_price (hp : ∀ᶠ i in l, p i ∈ Ioo (0:ℝ) 1) (hR : Tendsto R l atTop)
    (hB : ∀ η ∈ Ioo (0:ℝ) 1, Tendsto (fun i => B (p i) ((1-η) * log (1 / p i))) l (𝓝 0))
    (low : LowerHyp k J0 se l p R V q B)
    (up : ∀ κ' > kappa k J0 se, ∃ C : ℝ, ∀ᶠ i in l, V i ≤ κ' * log (R i) + C) :
    Tendsto (fun i => V i / log (R i)) l (𝓝 (kappa k J0 se)) := by
  refine tendsto_order.2 ⟨fun a ha => liminf_bound k J0 se hse hk hk0 hknn hJnn l p R V q B
    hp hR hB low ha, fun a ha => ?_⟩
  obtain ⟨κ', h1, h2⟩ := exists_between ha
  obtain ⟨C, hC⟩ := up κ' h1
  have hlog : Tendsto (fun i => log (R i)) l atTop := tendsto_log_atTop.comp hR
  have h3 : ∀ᶠ i in l, C / log (R i) < a - κ' :=
    (hlog.const_div_atTop C).eventually_lt_const (by linarith)
  filter_upwards [hC, h3, hlog.eventually_gt_atTop 0] with i hi h3i hlR
  have h4 : V i / log (R i) ≤ κ' + C / log (R i) := by
    rw [div_le_iff₀ hlR, add_mul, div_mul_cancel₀ _ hlR.ne']; exact hi
  linarith

/-! ### The counting sensor satisfies `hB` -/

lemma B_counting {p η : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hη : 0 ≤ η) :
    min 1 (p * exp ((1-η) * log (1 / p))) = p ^ η := by
  have h : p * exp ((1-η) * log (1 / p)) = p ^ η := by
    nth_rewrite 1 [← exp_log hp.1]
    rw [← exp_add, rpow_def_of_pos hp.1, one_div, log_inv]
    congr 1; ring
  rw [h, min_eq_right (rpow_le_one hp.1.le hp.2.le hη)]

lemma B_counting_tendsto (hp : ∀ᶠ i in l, p i ∈ Ioo (0:ℝ) 1) (hp0 : Tendsto p l (𝓝 0))
    (η : ℝ) (hη : η ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => min 1 (p i * exp ((1-η) * log (1 / p i)))) l (𝓝 0) := by
  have h := hp0.rpow_const (p := η) (Or.inr hη.1.le)
  rw [zero_rpow hη.1.ne'] at h
  refine h.congr' ?_
  filter_upwards [hp] with i hi
  exact (B_counting hi hη.1.le).symm

/-- Gaussian sensor, Chernoff form of the error. That the exact Neyman-Pearson power lies below it is not proved
here. -/
lemma B_gauss_tendsto (hp : ∀ᶠ i in l, p i ∈ Ioo (0:ℝ) 1) (hp0 : Tendsto p l (𝓝 0))
    (η : ℝ) (hη : η ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => exp (-(√(log (1 / p i)) - √((1-η) * log (1 / p i)))^2)) l (𝓝 0) := by
  have h1 : 0 < 1 - √(1-η) := by
    have : √(1-η) < √1 := sqrt_lt_sqrt (by linarith [hη.2]) (by linarith [hη.1])
    rw [sqrt_one] at this; linarith
  have hw : Tendsto p l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hp0, hp.mono fun i hi => hi.1⟩
  have hL : Tendsto (fun i => log (1 / p i)) l atTop := by
    have := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hw)
    refine this.congr (fun i => ?_)
    simp [Function.comp, one_div, log_inv]
  have h2 : Tendsto (fun i => (1 - √(1-η))^2 * log (1 / p i)) l atTop :=
    hL.const_mul_atTop (pow_pos h1 2)
  refine (tendsto_exp_neg_atTop_nhds_zero.comp h2).congr' ?_
  filter_upwards [hp] with i hi
  have hL0 : 0 ≤ log (1 / p i) := log_nonneg (by rw [le_div_iff₀ hi.1]; linarith [hi.2])
  simp only [Function.comp]
  rw [sqrt_mul (by linarith [hη.2])]
  congr 1
  obtain ⟨a, ha, hae⟩ : ∃ a, 0 ≤ a ∧ log (1 / p i) = a^2 := ⟨_, sqrt_nonneg _, (sq_sqrt hL0).symm⟩
  rw [hae, sqrt_sq ha]
  ring

end PriceLimit
