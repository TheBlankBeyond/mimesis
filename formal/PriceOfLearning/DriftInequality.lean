import PriceOfLearning.DriftInequalityRegions

/-!
# White noise with drift: the pointwise verification inequality for all `κ ≤ 1`
-/

namespace DriftInequality

/-- `W = f(Z)τ + s q + N Z ≥ 1` in all cases, `f(Z) = min(1/κ, Z^(-1/2))`. The dose rate `y`
enters through `w = y/κ`, with `1 ≤ κw ∨ 1 ≤ w²Z`. -/
theorem W_ge_one {p κ s Z w : ℝ} (hp : 0 < p) (hp1 : p < 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 < s) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (hsafe : 1 ≤ κ * w ∨ 1 ≤ w ^ 2 * Z) :
    let μ := 1 / (1 + 2 * p)
    let x := 1 / (p + (1 - p) * s)
    let q := if 1 ≤ s then 0 else 1 - 2 * μ / s ^ 3 - μ * x ^ 2
    let N := if 1 < Z then μ else 0
    1 ≤ (1 - q - x ^ 2 * N) * w + s * q + N * Z := by
  intro μ x q N
  have h2p : 0 < 1 + 2 * p := by linarith
  have hμ0 : 0 < μ := one_div_pos.2 h2p
  have hμ1 : μ < 1 := by
    show 1 / (1 + 2 * p) < 1
    rw [div_lt_one h2p]; linarith
  have hμ3 : 1 < 3 * μ := by
    have : 3 * μ = 3 / (1 + 2 * p) := by simp only [μ]; ring
    rw [this, one_lt_div h2p]; linarith
  have hq0 : 0 < 1 - p := by linarith
  have hD : 0 < p + (1 - p) * s := by positivity
  have hx0 : 0 < x := one_div_pos.2 hD
  -- `Z ≤ 1` forces `w ≥ 1`
  have hwZ : Z ≤ 1 → 1 ≤ w := by
    intro hZ1
    rcases hsafe with h | h
    · nlinarith [mul_le_mul_of_nonneg_right hκ1 hw]
    · have h1 := mul_le_mul_of_nonneg_left hZ1 (sq_nonneg w)
      nlinarith
  -- `Z > 1`: AM-GM for `τ w + μ Z`
  have amgm : ∀ τ c : ℝ, 0 < c → 0 ≤ τ → 2 * μ * c ^ 3 ≤ τ → 1 < Z →
      3 * μ * c ^ 2 ≤ τ * w + μ * Z := by
    intro τ c hc hτ hτc hZ1
    have hw0 : 0 < w := by
      rcases hw.lt_or_eq with h' | h'
      · exact h'
      rcases hsafe with h | h <;> rw [← h'] at h <;> norm_num at h
    have hZw : 1 / w ^ 2 ≤ Z := by
      rcases hsafe with h | h
      · have : 1 ≤ w := by nlinarith [mul_le_mul_of_nonneg_right hκ1 hw]
        have : 1 / w ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hw0 2)]; exact one_le_pow₀ this
        linarith
      · rw [div_le_iff₀ (pow_pos hw0 2), mul_comm]; exact h
    have h1 : 3 * μ * c ^ 2 ≤ 2 * μ * c ^ 3 * w + μ * (1 / w ^ 2) := by
      have e : 2 * μ * c ^ 3 * w + μ * (1 / w ^ 2) - 3 * μ * c ^ 2
          = μ * ((c * w - 1) ^ 2 * (2 * (c * w) + 1)) / w ^ 2 := by
        field_simp; ring
      have : 0 ≤ μ * ((c * w - 1) ^ 2 * (2 * (c * w) + 1)) / w ^ 2 :=
        div_nonneg (mul_nonneg hμ0.le (mul_nonneg (sq_nonneg _) (by positivity)))
          (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right hτc hw
    have := mul_le_mul_of_nonneg_left hZw hμ0.le
    linarith
  by_cases hs1 : 1 ≤ s
  · have hq : q = 0 := if_pos hs1
    rw [hq]
    have hx1 : x ≤ 1 := by
      simp only [x]; rw [div_le_one hD]
      have := mul_le_mul_of_nonneg_left hs1 hq0.le
      linarith
    by_cases hZ1 : 1 < Z
    · have hN : N = μ := if_pos hZ1
      rw [hN]
      set τ := 1 - x ^ 2 * μ with hτ
      have hτμ : 1 - μ ≤ τ := by
        have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hx0.le hx1) hμ0.le
        rw [hτ]; linarith
      have hτ0 : 0 < τ := by linarith
      have key : 1 ≤ τ * w + μ * Z := by
        rcases le_total τ (2 * μ) with h | h
        · -- minimum at `Z = 1`
          rcases le_total 1 w with hw1 | hw1
          · have := mul_le_mul_of_nonneg_left hw1 hτ0.le
            have := mul_le_mul_of_nonneg_left hZ1.le hμ0.le
            linarith
          · have hw0 : 0 < w := by
              rcases hw.lt_or_eq with h' | h'
              · exact h'
              rcases hsafe with h | h <;> rw [← h'] at h <;> norm_num at h
            have hZw : 1 ≤ w ^ 2 * Z := by
              rcases hsafe with h | h
              · have : 1 ≤ w := by nlinarith [mul_le_mul_of_nonneg_right hκ1 hw]
                have : w = 1 := le_antisymm hw1 this
                rw [this]; linarith
              · exact h
            have h1 : τ + μ ≤ τ * w + μ * (1 / w ^ 2) := by
              have e : τ * w + μ * (1 / w ^ 2) - (τ + μ)
                  = (1 - w) * (μ * (1 + w) - τ * w ^ 2) / w ^ 2 := by
                field_simp; ring
              have h2 : 0 ≤ μ * (1 + w) - τ * w ^ 2 := by
                have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg w)
                have h4 : 0 ≤ μ * ((1 - w) * (1 + 2 * w)) :=
                  mul_nonneg hμ0.le (mul_nonneg (by linarith) (by linarith))
                nlinarith
              have : 0 ≤ (1 - w) * (μ * (1 + w) - τ * w ^ 2) / w ^ 2 :=
                div_nonneg (mul_nonneg (by linarith) h2) (sq_nonneg w)
              linarith
            have h5 : 1 / w ^ 2 ≤ Z := by
              rw [div_le_iff₀ (pow_pos hw0 2), mul_comm]; exact hZw
            have := mul_le_mul_of_nonneg_left h5 hμ0.le
            linarith
        · have := amgm τ 1 one_pos hτ0.le (by linarith) hZ1
          linarith
      nlinarith
    · have hN : N = 0 := if_neg hZ1
      rw [hN]
      have := hwZ (not_lt.1 hZ1)
      linarith
  · have hs1' : s < 1 := not_le.1 hs1
    have hq : q = 1 - 2 * μ / s ^ 3 - μ * x ^ 2 := if_neg hs1
    have hx1 : 1 ≤ x := by
      simp only [x]; rw [le_div_iff₀ hD]
      have := mul_le_mul_of_nonneg_left hs1'.le hq0.le
      linarith
    have hμs : μ ≤ μ / s ^ 3 := by
      rw [le_div_iff₀ (pow_pos hs 3)]
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 3) hs.le hs1'.le) hμ0.le
      linarith
    have hμx : μ ≤ μ * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hx1) hμ0.le
      linarith
    have hqneg : q < 0 := by
      have e : 2 * μ / s ^ 3 = 2 * (μ / s ^ 3) := by ring
      rw [hq, e]; linarith
    by_cases hZ1 : 1 < Z
    · have hN : N = μ := if_pos hZ1
      rw [hN]
      have e : 1 - q - x ^ 2 * μ = 2 * μ * (1 / s) ^ 3 := by rw [hq]; field_simp; ring
      rw [e]
      have h1 := amgm _ (1 / s) (one_div_pos.2 hs) (by positivity) le_rfl hZ1
      have h2 := F_ge_one hp hp1 hs
      change 1 ≤ μ / s ^ 2 + s * (1 - μ * x ^ 2) at h2
      have e2 : 3 * μ * (1 / s) ^ 2 + s * q = μ / s ^ 2 + s * (1 - μ * x ^ 2) := by
        rw [hq]; field_simp; ring
      linarith
    · have hN : N = 0 := if_neg hZ1
      rw [hN]
      have hw1 := hwZ (not_lt.1 hZ1)
      have h1 := mul_le_mul_of_nonneg_left hw1 (show 0 ≤ 1 - q by linarith)
      have h2 := mul_le_mul_of_nonpos_right hs1'.le hqneg.le
      linarith

/-- **Differential inequality** `y + g'(ρ)ρ' - m 1{u>u*} u' ≥ κ` for every `κ ≤ 1`. -/
theorem differential_inequality_all {lam κ ρ u y : ℝ} (hl : 0 < lam) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (hsafe : 1 ≤ y ∨ 1 ≤ y ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u / lam)) :
    let p := 1 / (1 + lam * κ)
    let μ := 1 / (1 + 2 * p)
    let m := μ / (lam * p ^ 2)
    let ustar := p * (1 - p) / 2
    let q := if ρ ≤ p then 0
      else 1 - 2 * μ / ((1 - ρ) / (lam * ρ * κ)) ^ 3 - μ * (ρ / p) ^ 2
    κ ≤ y + (q / (lam * ρ) * (1 - ρ - lam * ρ * y)
      - m * (if ustar < u then -2 * u + lam * y * ρ ^ 2 else 0)) := by
  intro p μ m ustar q
  have h1l : 0 < 1 + lam * κ := by positivity
  have hp : 0 < p := one_div_pos.2 h1l
  have hp1 : p < 1 := by
    show 1 / (1 + lam * κ) < 1
    rw [div_lt_one h1l]; have := mul_pos hl hκ; linarith
  set s := (1 - ρ) / (lam * ρ * κ) with hs
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have hx : ρ / p = 1 / (p + (1 - p) * s) := by
    have e : p + (1 - p) * s = p / ρ := by
      rw [hs]; simp only [p]; field_simp; ring
    rw [e, one_div_div]
  have hsp : 1 ≤ s ↔ ρ ≤ p := by
    have e : p = 1 / (1 + lam * κ) := rfl
    rw [hs, e, le_div_iff₀ (by positivity), le_div_iff₀ h1l]
    constructor <;> intro h <;> nlinarith
  set Z := κ ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u / lam) with hZ
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hZu : ustar < u ↔ 1 < Z := by
    have hus : 0 < ustar := by
      show 0 < p * (1 - p) / 2
      have := mul_pos hp (show 0 < 1 - p by linarith)
      linarith
    have e : Z = u / ustar := by
      rw [hZ]; simp only [ustar, p]; field_simp; ring
    rw [e, one_lt_div hus]
  have hw : 0 ≤ y / κ := div_nonneg hy hκ.le
  have hsafe' : 1 ≤ κ * (y / κ) ∨ 1 ≤ (y / κ) ^ 2 * Z := by
    have e1 : κ * (y / κ) = y := by field_simp
    have e2 : (y / κ) ^ 2 * Z = y ^ 2 * (2 * (1 + lam * κ) ^ 2 / κ ^ 3 * u / lam) := by
      rw [hZ]; field_simp
    rw [e1, e2]; exact hsafe
  have hW := W_ge_one hp hp1 hκ hκ1 hs0 hZ0 hw hsafe'
  simp only at hW
  rw [← hx] at hW
  have hq : (if 1 ≤ s then 0 else 1 - 2 * (1 / (1 + 2 * p)) / s ^ 3
      - 1 / (1 + 2 * p) * (ρ / p) ^ 2) = q := by
    simp only [q, μ, hsp]
    rfl
  rw [hq] at hW
  change 1 ≤ (1 - q - (ρ / p) ^ 2 * (if 1 < Z then μ else 0)) * (y / κ) + s * q
    + (if 1 < Z then μ else 0) * Z at hW
  have hW' := mul_le_mul_of_nonneg_left hW hκ.le
  rw [mul_one] at hW'
  refine hW'.trans (le_of_eq ?_)
  have hqterm : q / (lam * ρ) * (1 - ρ - lam * ρ * y) = q * (κ * s - y) := by
    rw [hs]; field_simp
  rw [hqterm]
  by_cases h : ustar < u
  · rw [if_pos h, if_pos (hZu.1 h)]
    have h1 : m * lam * ρ ^ 2 = μ * (ρ / p) ^ 2 := by simp only [m]; field_simp
    have h2 : μ * Z * κ = 2 * m * u := by
      rw [hZ]; simp only [m, p]; field_simp
    have e : κ * ((1 - q - (ρ / p) ^ 2 * μ) * (y / κ) + s * q + μ * Z)
        = (1 - q - (ρ / p) ^ 2 * μ) * y + κ * s * q + μ * Z * κ := by field_simp
    rw [e, h2]; linear_combination y * h1
  · rw [if_neg h, if_neg (mt hZu.2 h)]
    field_simp; ring

end DriftInequality
