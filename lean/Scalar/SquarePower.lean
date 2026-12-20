import Mathlib

/-! Scalar inequalities for the square function. The parameter a is half
the desired exponent. All square-function arguments are squared lengths. -/

noncomputable section

namespace Lewis.Bridge.SqStep

variable {a s t : ℝ}

theorem power_step (ha : 1 < a) (hs : 0 ≤ s) :
    s ^ (a - 1) * s = s ^ a := by
  rw [← Real.rpow_add_one' hs (show a - 1 + 1 ≠ 0 by linarith), sub_add_cancel]

/-- The supporting line to the positive power, including the origin. -/
private theorem power_tangent (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ a + a * s ^ (a - 1) * (t - s) ≤ t ^ a := by
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow (show a ≠ 0 by linarith),
      Real.zero_rpow (show a - 1 ≠ 0 by linarith), mul_zero, zero_mul, add_zero]
    exact Real.rpow_nonneg ht _
  have hn : -1 ≤ t / s - 1 := by linarith [div_nonneg ht hs]
  have h := one_add_mul_self_le_rpow_one_add hn ha.le
  rw [show 1 + (t / s - 1) = t / s by ring, Real.div_rpow ht hs] at h
  have hl := (le_div_iff₀ (Real.rpow_pos_of_pos hp a)).mp h
  refine le_trans (le_of_eq ?_) hl
  rw [Real.rpow_sub_one hp.ne']
  field_simp [hp.ne']

/-- The power increment of the increasing quadratic variation. -/
theorem increment (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ a - s ^ a ≤
      (a * 2 ^ (a - 1)) * (s ^ (a - 1) * t + t ^ a) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 ≤ a - 1 := sub_nonneg.mpr ha.le
  have hu : (s + t) ^ (a - 1) ≤
      2 ^ (a - 1) * (s ^ (a - 1) + t ^ (a - 1)) := by
    rcases le_total t s with h | h
    · have h1 := Real.rpow_le_rpow (add_nonneg hs ht) (show s + t ≤ 2 * s by linarith) ha1
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg ht _)) (by positivity))
    · have h1 := Real.rpow_le_rpow (add_nonneg hs ht) (show s + t ≤ 2 * t by linarith) ha1
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Real.rpow_nonneg hs _)) (by positivity))
  have h1 := power_tangent ha (add_nonneg hs ht) hs
  have h2 := mul_le_mul_of_nonneg_left hu (mul_nonneg ha0.le ht)
  rw [← power_step ha ht]
  linarith only [h1, h2]

/-- The midpoint Clarkson inequality applied to the two real numbers x and y. -/
private theorem midpoint (ha : 1 < a) (x y : ℝ) :
    (((x + y) / 2) ^ 2) ^ a + ((y - x) ^ 2 / 4) ^ a ≤
      ((x ^ 2) ^ a + (y ^ 2) ^ a) / 2 := by
  have h := Real.add_rpow_le_rpow_add (sq_nonneg ((x + y) / 2))
    (div_nonneg (sq_nonneg (y - x)) (by norm_num : (0 : ℝ) ≤ 4)) ha.le
  refine h.trans ?_
  rw [show ((x + y) / 2) ^ 2 + (y - x) ^ 2 / 4 =
    (1 / 2 : ℝ) * x ^ 2 + 1 / 2 * y ^ 2 by ring]
  have hj := (convexOn_rpow ha.le).2
    (show x ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg x)
    (show y ^ 2 ∈ Set.Ici (0 : ℝ) from sq_nonneg y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hj
  linarith only [hj]

/-- Strong convexity in the form needed after testing against a martingale difference. -/
theorem difference (ha : 1 < a) (x y : ℝ) :
    ((y - x) ^ 2) ^ a ≤ (4 ^ a / 2) *
      ((y ^ 2) ^ a - (x ^ 2) ^ a - 2 * a * (x ^ 2) ^ (a - 1) * x * (y - x)) := by
  have h := midpoint ha x y
  rw [Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)] at h
  have htan := power_tangent ha (sq_nonneg x) (sq_nonneg ((x + y) / 2))
  have ha0 := (zero_lt_one.trans ha).le
  have hgap := mul_nonneg (mul_nonneg ha0 (Real.rpow_nonneg (sq_nonneg x) (a - 1)))
    (sq_nonneg (y - x))
  rw [show (4 : ℝ) ^ a / 2 * ((y ^ 2) ^ a - (x ^ 2) ^ a -
      2 * a * (x ^ 2) ^ (a - 1) * x * (y - x)) =
      (((y ^ 2) ^ a - (x ^ 2) ^ a - 2 * a * (x ^ 2) ^ (a - 1) * x * (y - x)) / 2)
        * 4 ^ a by ring]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ a)).mp
  linarith only [h, htan, hgap]

end Lewis.Bridge.SqStep

