import Mathlib

/-! Scalar estimates for k iterations of the quadrilateral construction. -/

noncomputable section
namespace Lewis.Bridge

variable {p L : ℝ} {k : ℕ}

/-- With δ = k^(-1/p), the total expansion of squared edge lengths is
uniformly bounded by exp(2/p). -/
theorem diamond_growth (hp : 2 < p) (hk : 0 < k) :
    ((1 + ((k : ℝ) ^ (-1 / p)) ^ p) ^ (2 / p)) ^ k ≤ Real.exp (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : ((k : ℝ) ^ (-1 / p)) ^ p = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hk0.le, div_mul_cancel₀ _ hp0.ne', Real.rpow_neg_one]
  have hb : 1 + (k : ℝ)⁻¹ ≤ Real.exp ((k : ℝ)⁻¹) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hx : 0 ≤ 1 + (k : ℝ)⁻¹ := by positivity
  rw [hd, ← Real.rpow_mul_natCast hx]
  refine (Real.rpow_le_rpow hx hb (show 0 ≤ 2 / p * (k : ℝ) by positivity)).trans_eq ?_
  rw [← Real.exp_mul, mul_left_comm, inv_mul_cancel₀ hk0.ne', mul_one]

private theorem diamond_scale (hp : 2 < p) (hk : 0 < k) :
    ((k : ℝ) ^ |1 / 2 - 1 / p|) ^ 2 = (k : ℝ) * ((k : ℝ) ^ (-1 / p)) ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdiff : 0 ≤ 1 / 2 - 1 / p := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp.le)
  rw [abs_of_nonneg hdiff, ← Real.rpow_mul_natCast hk0.le, ← Real.rpow_mul_natCast hk0.le,
    mul_comm (k : ℝ), ← Real.rpow_add_one hk0.ne']
  congr 1
  push_cast
  ring

theorem diamond_rate (hp : 2 < p) (hk : 0 < k) (hL : 1 ≤ L)
    (h : (k : ℝ) * ((k : ℝ) ^ (-1 / p)) ^ 2 ≤
      ((1 + ((k : ℝ) ^ (-1 / p)) ^ p) ^ (2 / p)) ^ k * L ^ 2) :
    Real.exp (-1 / p) * (k : ℝ) ^ |1 / 2 - 1 / p| ≤ L := by
  have h' := h.trans (mul_le_mul_of_nonneg_right (diamond_growth hp hk) (sq_nonneg L))
  have hn : 0 ≤ Real.exp (-1 / p) * (k : ℝ) ^ |1 / 2 - 1 / p| := by positivity
  refine (sq_le_sq₀ hn (zero_le_one.trans hL)).mp ?_
  rw [mul_pow, diamond_scale hp hk]
  refine (mul_le_mul_of_nonneg_left h' (sq_nonneg (Real.exp (-1 / p)))).trans_eq ?_
  rw [← mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
    show -1 / p + -1 / p + 2 / p = 0 by ring, Real.exp_zero, one_mul]

end Lewis.Bridge

