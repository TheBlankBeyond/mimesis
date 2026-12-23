import Mathlib

/-!
# White noise with drift: algebraic lemmas and a first verification inequality
-/

namespace DriftInequality

/-- The cubic of the factorisation. -/
noncomputable def Q (p r : ℝ) : ℝ := r ^ 3 - (3 - 2 * p) * r ^ 2 + (1 - 4 * p ^ 2) / p * r + 1 + 2 * p

theorem Q_pos {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) : 0 < Q p r := by
  have hc : (1 - 4 * p ^ 2) / p = 1 / p - 4 * p := by field_simp
  have hQ1 : 0 < 1 / p - 1 := by
    have : 1 < 1 / p := by rw [lt_div_iff₀ hp]; linarith
    linarith
  unfold Q; rw [hc]
  rcases le_total p (1 / 2) with h | h
  · have e : r ^ 3 - (3 - 2 * p) * r ^ 2 + (1 / p - 4 * p) * r + 1 + 2 * p
        = (1 - r) * (1 + 2 * p) + r * (1 / p - 1) + r * ((1 - r) * (2 - 2 * p - r)) := by ring
    rw [e]
    have h3 : 0 ≤ r * ((1 - r) * (2 - 2 * p - r)) :=
      mul_nonneg hr (mul_nonneg (by linarith) (by linarith))
    rcases lt_or_ge r 1 with hr' | hr'
    · have := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + 2 * p by linarith)
      have := mul_nonneg hr hQ1.le
      linarith
    · have : r = 1 := le_antisymm hr1 hr'
      subst this; linarith
  · have e : r ^ 3 - (3 - 2 * p) * r ^ 2 + (1 / p - 4 * p) * r + 1 + 2 * p
        = (1 / p - 1) + (1 - r) * (-(r ^ 2 - 2 * (1 - p) * r - 2 - 2 * p + 1 / p)) := by ring
    rw [e]
    have h2 : 1 / p ≤ 2 := by rw [div_le_iff₀ hp]; linarith
    have h3 : r ^ 2 - 2 * (1 - p) * r ≤ 2 * p - 1 := by
      rcases le_total r (2 * (1 - p)) with h' | h'
      · have := mul_nonneg hr (sub_nonneg.2 h')
        nlinarith
      · nlinarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ r - 1 + 2 * p by linarith)]
    have h4 : 0 ≤ -(r ^ 2 - 2 * (1 - p) * r - 2 - 2 * p + 1 / p) := by
      linarith
    have := mul_nonneg (show 0 ≤ 1 - r by linarith) h4
    linarith

/-- The polynomial identity behind the factorisation, `x = r/p`. -/
theorem factor_poly {p x : ℝ} (hp : p ≠ 0) :
    x ^ 3 * (1 - p) ^ 3 + (1 - p * x) ^ 3 * (1 + 2 * p - x ^ 2)
      - (1 + 2 * p) * (1 - p) * x * (1 - p * x) ^ 2 = (x - 1) ^ 2 * Q p (p * x) := by
  unfold Q; field_simp; ring

/-- `F(s) = μ/s² + s(1 - μx²) ≥ 1`, with `μ = 1/(1+2p)`, `x = 1/(p+(1-p)s)`. -/
theorem F_ge_one {p s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) :
    1 ≤ 1 / (1 + 2 * p) / s ^ 2 + s * (1 - 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2) := by
  have hq : 0 < 1 - p := by linarith
  have hD : 0 < p + (1 - p) * s := by positivity
  set x := 1 / (p + (1 - p) * s) with hx
  have hx0 : 0 < x := one_div_pos.2 hD
  have h2p : 0 < 1 + 2 * p := by linarith
  have hs' : s = (1 - p * x) / (x * (1 - p)) := by
    rw [hx]; field_simp; ring
  have hr1 : p * x ≤ 1 := by
    rw [hx, mul_one_div, div_le_one hD]
    have := mul_pos hq hs
    linarith
  have key : 1 / (1 + 2 * p) / s ^ 2 + s * (1 - 1 / (1 + 2 * p) * x ^ 2) - 1
      = (x - 1) ^ 2 * Q p (p * x) / ((1 + 2 * p) * s ^ 2 * x ^ 3 * (1 - p) ^ 3) := by
    rw [← factor_poly hp.ne']
    have e : s ^ 3 * x ^ 3 * (1 - p) ^ 3 = (1 - p * x) ^ 3 := by
      rw [hs']; field_simp
    have e2 : s ^ 2 * x ^ 2 * (1 - p) ^ 2 = (1 - p * x) ^ 2 := by
      rw [hs']; field_simp
    rw [← e, ← e2]; field_simp
  have hQ := Q_pos hp hp1 (mul_nonneg hp.le hx0.le) hr1
  have : 0 ≤ (x - 1) ^ 2 * Q p (p * x) / ((1 + 2 * p) * s ^ 2 * x ^ 3 * (1 - p) ^ 3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ.le) (by positivity)
  linarith

/-- The region `k ≥ 1`: `s(1 - μx²) ≥ 1` for `s ≥ 1/κ`, `κ² + κ ≤ 1`. -/
theorem far_ge_one {p κ s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) (hg : κ ^ 2 + κ ≤ 1)
    (hs : 1 / κ ≤ s) : 1 ≤ s * (1 - 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2) := by
  have hκ23 : κ ≤ 2 / 3 := by nlinarith
  have h2p : 0 < 1 + 2 * p := by linarith
  set c := 1 - κ with hc
  have hc0 : 0 < c := by linarith
  have hd : 0 < 1 - p * c := by
    have := mul_le_mul_of_nonneg_right hp1.le hc0.le
    linarith
  -- the cubic `h(p) = (1-pc)²(1+2p)` is at least `min (1, 3κ²)`
  have hh : κ ^ 2 ≤ (1 - κ) * ((1 - p * c) ^ 2 * (1 + 2 * p)) := by
    rcases le_total (p * c) (κ / 3) with h | h
    · have h1 : 1 ≤ (1 - p * c) ^ 2 * (1 + 2 * p) := by
        have e : (1 - p * c) ^ 2 * (1 + 2 * p) - 1
            = p * (2 * (p * c) ^ 2 - (3 + κ) * (p * c) + 2 * κ) := by rw [hc]; ring
        have h0 : 0 ≤ p * c := mul_nonneg hp.le hc0.le
        have : 0 ≤ 2 * (p * c) ^ 2 - (3 + κ) * (p * c) + 2 * κ := by
          nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 3 + κ by linarith)]
        have := mul_nonneg hp.le this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le]
    · set d := 1 - p * c with hdd
      have hdκ : κ ≤ d := by
        have := mul_le_mul_of_nonneg_right hp1.le hc0.le
        linarith
      have hd1 : d ≤ 1 - κ / 3 := by linarith
      have e : (1 - κ) * (d ^ 2 * (1 + 2 * p)) = d ^ 2 * (3 - κ - 2 * d) := by
        rw [hdd, hc]; ring
      have h2 : 0 ≤ -2 * d ^ 2 + 3 * (1 - κ) * d + 3 * κ * (1 - κ) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hdκ) (sub_nonneg.2 hd1)]
      have h3 := mul_nonneg (sub_nonneg.2 hdκ) h2
      have h4 : κ ^ 2 ≤ 3 * κ ^ 2 * (1 - κ) := by nlinarith [sq_nonneg κ]
      rw [e]; nlinarith
  have hs0 : 0 < s := lt_of_lt_of_le (one_div_pos.2 hκ) hs
  have hsκ : 1 ≤ s * κ := by rwa [div_le_iff₀ hκ] at hs
  have hq : 0 < 1 - p := by linarith
  have hD : 0 < p + (1 - p) * s := by positivity
  have hDκ : 1 - p * c ≤ κ * (p + (1 - p) * s) := by
    have := mul_le_mul_of_nonneg_left hsκ hq.le
    rw [hc]; nlinarith
  have hsq : (1 - p * c) ^ 2 ≤ κ ^ 2 * (p + (1 - p) * s) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hd.le hDκ 2
  have hμx : 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2 ≤ 1 - κ := by
    have e : 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2
        = 1 / ((1 + 2 * p) * (p + (1 - p) * s) ^ 2) := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h5 : κ ^ 2 * 1 ≤ κ ^ 2 * ((1 - κ) * ((1 + 2 * p) * (p + (1 - p) * s) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc0.le h2p.le)
      nlinarith
    exact le_of_mul_le_mul_left h5 (pow_pos hκ 2)
  have := mul_le_mul_of_nonneg_left
    (show κ ≤ 1 - 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2 by linarith) hs0.le
  linarith

/-- The middle region `2/3 < k < 1`. -/
theorem mid_ge_one {p κ s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) (hg : κ ^ 2 + κ ≤ 1)
    (hs0 : 2 / (3 * κ) ≤ s) (hs1 : s ≤ 1 / κ) :
    1 ≤ s * (1 - 1 / (1 + 2 * p) * (1 / (p + (1 - p) * s)) ^ 2)
      + 27 * (1 / (1 + 2 * p)) * κ ^ 2 / 4 * (1 - κ * s) := by
  set μ := 1 / (1 + 2 * p) with hμ
  have h2p : 0 < 1 + 2 * p := by linarith
  have hμ0 : 0 < μ := one_div_pos.2 h2p
  set c := 27 * μ * κ ^ 2 / 4 with hcdef
  set q := 1 - p with hqdef
  have hq : 0 < q := by rw [hqdef]; linarith
  have hκ62 : κ ≤ 0.6181 := by nlinarith
  set B : ℝ → ℝ := fun t => t * (1 - μ * (1 / (p + q * t)) ^ 2) + c * (1 - κ * t) with hB
  show 1 ≤ B s
  set a := 2 / (3 * κ) with ha
  set b := 1 / κ with hb
  have ha1 : 1.07 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity)]; linarith
  have ha0 : 0 < a := by linarith
  have hBa : 1 ≤ B a := by
    have h := F_ge_one hp hp1 ha0
    have e : B a = μ / a ^ 2 + a * (1 - μ * (1 / (p + q * a)) ^ 2) := by
      have : c * (1 - κ * a) = μ / a ^ 2 := by
        rw [hcdef, ha]; field_simp; ring
      simp only [hB]; rw [this]; ring
    rw [e]; exact h
  have hBb : 1 ≤ B b := by
    have h := far_ge_one hp hp1 hκ hg (le_refl (1 / κ))
    have : c * (1 - κ * b) = 0 := by rw [hb]; field_simp; ring
    simp only [hB]; rw [this, add_zero]; exact h
  -- difference quotient
  have slope : ∀ t1 t2 : ℝ, 0 < t1 → 0 < t2 → B t2 - B t1
      = (t2 - t1) * (1 - c * κ + μ * ((q ^ 2 * t1 * t2 - p ^ 2) /
          ((p + q * t1) ^ 2 * (p + q * t2) ^ 2))) := by
    intro t1 t2 h1 h2
    have d1 : 0 < p + q * t1 := by positivity
    have d2 : 0 < p + q * t2 := by positivity
    simp only [hB]; field_simp; ring
  rcases eq_or_lt_of_le hs0 with h | hsa
  · rw [← h]; exact hBa
  have hs0' : 0 < s := ha0.trans hsa
  rcases eq_or_lt_of_le hs1 with h | hsb
  · rw [h]; exact hBb
  rcases le_total p 0.3 with hp3 | hp3
  · -- concave case
    by_contra hcon
    push Not at hcon
    have hb0 : 0 < b := hs0'.trans hsb
    have D0 : 0 < p + q * a := by positivity
    have D1 : 0 < p + q * s := by positivity
    have D2 : 0 < p + q * b := by positivity
    have h2a : 2 * p ≤ q * a := by
      have := mul_le_mul (show (0.7:ℝ) ≤ q by rw [hqdef]; linarith) ha1 (by norm_num) hq.le
      linarith
    have h2s : 2 * p ≤ q * s := h2a.trans (mul_le_mul_of_nonneg_left hsa.le hq.le)
    have h2b : 2 * p ≤ q * b := h2s.trans (mul_le_mul_of_nonneg_left hsb.le hq.le)
    have conc : (q ^ 2 * s * b - p ^ 2) / ((p + q * s) ^ 2 * (p + q * b) ^ 2)
        ≤ (q ^ 2 * a * s - p ^ 2) / ((p + q * a) ^ 2 * (p + q * s) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : p ^ 2 * (2 * p + q * a + q * b)
          ≤ q * s * ((q * a) * (q * b) - p ^ 2) := by
        have h6 : p ^ 2 ≤ (q * a) * (q * b) := by
          have := mul_le_mul h2a h2b (by linarith) (by linarith)
          nlinarith [sq_nonneg p]
        have h7 := mul_le_mul_of_nonneg_right h2s (sub_nonneg.2 h6)
        have h8 : p * (2 * p + q * a + q * b) ≤ 2 * ((q * a) * (q * b) - p ^ 2) := by
          nlinarith [mul_nonneg (sub_nonneg.2 h2a) (sub_nonneg.2 h2b),
            mul_le_mul_of_nonneg_left h2a hp.le, mul_le_mul_of_nonneg_left h2b hp.le]
        have h9 := mul_le_mul_of_nonneg_left h8 hp.le
        nlinarith
      have hab : 0 ≤ b - a := by linarith
      have h10 := mul_nonneg (mul_nonneg hq.le hab) (sub_nonneg.2 key)
      have e : (q ^ 2 * a * s - p ^ 2) * ((p + q * s) ^ 2 * (p + q * b) ^ 2)
          - (q ^ 2 * s * b - p ^ 2) * ((p + q * a) ^ 2 * (p + q * s) ^ 2)
          = (p + q * s) ^ 2 * (q * (b - a)
              * (q * s * ((q * a) * (q * b) - p ^ 2) - p ^ 2 * (2 * p + q * a + q * b))) := by
        ring
      have := mul_nonneg (sq_nonneg (p + q * s)) h10
      linarith
    have l := slope a s ha0 hs0'
    have r := slope s b hs0' hb0
    have m1 : 1 - c * κ + μ * ((q ^ 2 * a * s - p ^ 2) /
        ((p + q * a) ^ 2 * (p + q * s) ^ 2)) < 0 := by
      by_contra h
      push Not at h
      have := mul_nonneg (show 0 ≤ s - a by linarith) h
      linarith
    have m2 : 0 < 1 - c * κ + μ * ((q ^ 2 * s * b - p ^ 2) /
        ((p + q * s) ^ 2 * (p + q * b) ^ 2)) := by
      by_contra h
      push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - s by linarith) h
      linarith
    have := mul_le_mul_of_nonneg_left conc hμ0.le
    linarith
  · -- increasing case
    have l := slope a s ha0 hs0'
    have hcκ : c * κ = μ * (27 * κ ^ 3 / 4) := by rw [hcdef]; ring
    have hκ3 : 27 * κ ^ 3 / 4 ≤ 1.6 := by
      have := pow_le_pow_left₀ hκ.le hκ62 3
      norm_num at this ⊢; linarith
    have h1 : 0 ≤ 1 - c * κ + μ * ((q ^ 2 * a * s - p ^ 2) /
        ((p + q * a) ^ 2 * (p + q * s) ^ 2)) := by
      have has : 1 ≤ a * s := by nlinarith
      have hqq : q ^ 2 ≤ q ^ 2 * a * s := by
        have := mul_le_mul_of_nonneg_left has (sq_nonneg q)
        nlinarith
      have hD1 : 1 ≤ p + q * a := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) hq.le
        rw [hqdef] at this ⊢; linarith
      have hD2 : 1 ≤ p + q * s := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ s by linarith) hq.le
        rw [hqdef] at this ⊢; linarith
      have hD : 1 ≤ (p + q * a) ^ 2 * (p + q * s) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ hD2)
      have hfrac : -(max (p ^ 2 - q ^ 2) 0) ≤ (q ^ 2 * a * s - p ^ 2) /
          ((p + q * a) ^ 2 * (p + q * s) ^ 2) := by
        rw [le_div_iff₀ (by linarith)]
        have h2 : 0 ≤ max (p ^ 2 - q ^ 2) 0 := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_left hD h2
        have h4 := le_max_left (p ^ 2 - q ^ 2) 0
        linarith
      have hmax : 27 * κ ^ 3 / 4 + max (p ^ 2 - q ^ 2) 0 ≤ 1 + 2 * p := by
        have e : p ^ 2 - q ^ 2 = 2 * p - 1 := by rw [hqdef]; ring
        rw [e]
        rcases le_total (2 * p - 1) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have h5 := mul_le_mul_of_nonneg_left hmax hμ0.le
      have h6 : μ * (1 + 2 * p) = 1 := by rw [hμ]; field_simp
      have h7 := mul_le_mul_of_nonneg_left hfrac hμ0.le
      rw [hcκ]; linarith
    have := mul_nonneg (show 0 ≤ s - a by linarith) h1
    linarith

/-- The multiplier `τ`. -/
noncomputable def tau (μ κ k : ℝ) : ℝ :=
  if k ≤ 2 / 3 then 2 * μ / (k / κ) ^ 3 else if k < 1 then 27 * μ * κ ^ 3 / 4 else 0

/-- `y ≥ -dV/dt + κ` in three regions, under `κ² + κ ≤ 1`. -/
theorem differential_inequality {lam κ ρ u y : ℝ} (hl : 0 < lam) (hκ : 0 < κ)
    (hg : κ ^ 2 + κ ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hsafe : 1 ≤ y ∨ 1 ≤ y ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u / lam)) :
    let p := 1 / (1 + lam * κ)
    let μ := 1 / (1 + 2 * p)
    let m := μ * (2 * (1 + lam * κ) ^ 2 / κ ^ 3) * κ ^ 3 / (2 * lam)
    let k := (1 - ρ) / (lam * ρ)
    κ ≤ y + ((1 - tau μ κ k - μ * (ρ / p) ^ 2) / (lam * ρ) * (1 - ρ - lam * y * ρ)
      - m * (-2 * u + lam * y * ρ ^ 2)) := by
  intro p μ m k
  have h1l : 0 < 1 + lam * κ := by positivity
  have hp : 0 < p := one_div_pos.2 h1l
  have hp1 : p < 1 := by
    show 1 / (1 + lam * κ) < 1
    rw [div_lt_one h1l]; have := mul_pos hl hκ; linarith
  have h2p : 0 < 1 + 2 * p := by linarith
  have hμ0 : 0 < μ := one_div_pos.2 h2p
  have hk : 0 < k := div_pos (by linarith) (mul_pos hl hρ)
  set s := k / κ with hs
  have hs0 : 0 < s := div_pos hk hκ
  have hks : k = κ * s := by rw [hs]; field_simp
  have hx : ρ / p = 1 / (p + (1 - p) * s) := by
    have e : p + (1 - p) * s = p / ρ := by
      rw [hs]
      simp only [k, p]; field_simp; ring
    rw [e, one_div_div]
  set z := 2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u / lam with hz
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hmu : 2 * m * u = μ * κ ^ 3 * z := by
    rw [hz]; simp only [m]; field_simp
  have hml : m * lam * ρ ^ 2 = μ * (ρ / p) ^ 2 := by
    simp only [m, p]; field_simp
  have expand : y + ((1 - tau μ κ k - μ * (ρ / p) ^ 2) / (lam * ρ) * (1 - ρ - lam * y * ρ)
      - m * (-2 * u + lam * y * ρ ^ 2))
      = tau μ κ k * y + (1 - tau μ κ k - μ * (ρ / p) ^ 2) * k + 2 * m * u := by
    have e : (1 - tau μ κ k - μ * (ρ / p) ^ 2) / (lam * ρ) * (1 - ρ - lam * y * ρ)
        = (1 - tau μ κ k - μ * (ρ / p) ^ 2) * (k - y) := by
      simp only [k]; field_simp
    rw [e]; linear_combination (-y) * hml
  rw [expand, hmu]
  unfold tau
  rw [← hs]
  split_ifs with c1 c2
  · have hsκ : 3 * (κ * s) ≤ 2 := by rw [← hks]; linarith
    have amgm : 3 * κ * μ / s ^ 2 ≤ 2 * μ / s ^ 3 * y + μ * κ ^ 3 * z := by
      rcases hsafe with h | h
      · have h1 : 3 * κ * μ / s ^ 2 ≤ 2 * μ / s ^ 3 := by
          rw [div_le_div_iff₀ (pow_pos hs0 2) (pow_pos hs0 3)]
          have := mul_le_mul_of_nonneg_left hsκ (mul_nonneg hμ0.le (pow_pos hs0 2).le)
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * μ / s ^ 3 by positivity)
        have : 0 ≤ μ * κ ^ 3 * z := by positivity
        linarith
      · have hy0 : 0 < y := by
          rcases hy.lt_or_eq with h' | h'
          · exact h'
          rw [← h'] at h; norm_num at h
        have hzy : 1 / y ^ 2 ≤ z := by
          rw [div_le_iff₀ (pow_pos hy0 2), mul_comm]; exact h
        have h1 : 3 * κ * μ / s ^ 2 ≤ 2 * μ / s ^ 3 * y + μ * κ ^ 3 * (1 / y ^ 2) := by
          have e : 2 * μ / s ^ 3 * y + μ * κ ^ 3 * (1 / y ^ 2) - 3 * κ * μ / s ^ 2
              = μ * ((y - s * κ) ^ 2 * (2 * y + s * κ)) / (s ^ 3 * y ^ 2) := by
            field_simp; ring
          have : 0 ≤ μ * ((y - s * κ) ^ 2 * (2 * y + s * κ)) / (s ^ 3 * y ^ 2) :=
            div_nonneg (mul_nonneg hμ0.le (mul_nonneg (sq_nonneg _) (by positivity)))
              (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_left hzy (show 0 ≤ μ * κ ^ 3 by positivity)
        linarith
    have hF := mul_le_mul_of_nonneg_left (F_ge_one hp hp1 hs0) hκ.le
    have e : 3 * κ * μ / s ^ 2 + (1 - 2 * μ / s ^ 3 - μ * (ρ / p) ^ 2) * k
        = κ * (μ / s ^ 2 + s * (1 - μ * (1 / (p + (1 - p) * s)) ^ 2)) := by
      rw [hx, hks]; field_simp; ring
    change κ * 1 ≤ κ * (μ / s ^ 2 + _) at hF
    linarith
  · have amgm : κ * (27 * μ * κ ^ 2 / 4) ≤ 27 * μ * κ ^ 3 / 4 * y + μ * κ ^ 3 * z := by
      have hA : 0 ≤ μ * κ ^ 3 := by positivity
      rcases hsafe with h | h
      · have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 27 * μ * κ ^ 3 / 4 by positivity)
        have := mul_nonneg hA hz0
        nlinarith
      · have hy0 : 0 < y := by
          rcases hy.lt_or_eq with h' | h'
          · exact h'
          rw [← h'] at h; norm_num at h
        have hzy : 1 / y ^ 2 ≤ z := by
          rw [div_le_iff₀ (pow_pos hy0 2), mul_comm]; exact h
        have h1 : 27 / 4 ≤ 27 / 4 * y + 1 / y ^ 2 := by
          have e : 27 / 4 * y + 1 / y ^ 2 - 27 / 4
              = (3 * y - 2) ^ 2 * (3 * y + 1) / (4 * y ^ 2) := by
            field_simp; ring
          have : 0 ≤ (3 * y - 2) ^ 2 * (3 * y + 1) / (4 * y ^ 2) :=
            div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hA
        have h3 := mul_le_mul_of_nonneg_left hzy hA
        nlinarith
    have hsa : 2 / (3 * κ) ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have := not_le.1 c1
      rw [hks] at this; nlinarith
    have hsb : s ≤ 1 / κ := by
      rw [le_div_iff₀ hκ, mul_comm, ← hks]; exact c2.le
    have hB := mul_le_mul_of_nonneg_left (mid_ge_one hp hp1 hκ hg hsa hsb) hκ.le
    have e : κ * (27 * μ * κ ^ 2 / 4) + (1 - 27 * μ * κ ^ 3 / 4 - μ * (ρ / p) ^ 2) * k
        = κ * (s * (1 - μ * (1 / (p + (1 - p) * s)) ^ 2) + 27 * μ * κ ^ 2 / 4 * (1 - κ * s)) := by
      rw [hx, hks]; ring
    change κ * 1 ≤ κ * (s * (1 - μ * (1 / (p + (1 - p) * s)) ^ 2)
      + 27 * μ * κ ^ 2 / 4 * (1 - κ * s)) at hB
    linarith
  · have hsb : 1 / κ ≤ s := by
      rw [div_le_iff₀ hκ, mul_comm, ← hks]; exact not_lt.1 c2
    have hC := mul_le_mul_of_nonneg_left (far_ge_one hp hp1 hκ hg hsb) hκ.le
    have e : (1 - 0 - μ * (ρ / p) ^ 2) * k
        = κ * (s * (1 - μ * (1 / (p + (1 - p) * s)) ^ 2)) := by
      rw [hx, hks]; ring
    change κ * 1 ≤ κ * (s * (1 - μ * (1 / (p + (1 - p) * s)) ^ 2)) at hC
    have : 0 ≤ μ * κ ^ 3 * z := by positivity
    linarith

end DriftInequality
