import Mathlib

/-! A single distortion constant, including the case n = 2. -/

noncomputable section
namespace Lewis.Bridge

def upperCost (p C : ℝ) := Real.sqrt (2 * C + 3 / Real.log 2 ^ |1 - 2 / p|)

theorem upperCost_pos (p : ℝ) {C : ℝ} (hC : 0 < C) : 0 < upperCost p C := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold upperCost
  positivity

theorem upperCost_bound (p : ℝ) {C : ℝ} (hC : 0 < C) {N n : ℕ}
    (hN : 2 ≤ N) (hn : N ≤ n) :
    1 ≤ upperCost p C * Real.log n ^ |1/2 - 1/p| ∧
    2 * (C * Real.log N ^ |1 - 2/p|) + 3 ≤ (upperCost p C * Real.log n ^ |1/2 - 1/p|)^2 := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hN'
  have h2 := Real.log_le_log ((show (0:ℝ) < 2 by norm_num).trans_le hN') hn'
  have hN0 := hl.trans_le h1
  have hn0 := hN0.trans_le h2
  have e : |1 - 2 / p| = |1 / 2 - 1 / p| * (2 : ℝ) := by
    rw [show 1 - 2 / p = (1 / 2 - 1 / p) * (2:ℝ) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : (Real.log n ^ |1 / 2 - 1 / p|)^2 = Real.log n ^ |1 - 2 / p| := by
    rw [← Real.rpow_mul_natCast hn0.le, e]
    norm_num
  let q := |1 - 2 / p|
  have hu := Real.rpow_pos_of_pos hl q
  have hs := Real.rpow_le_rpow hN0.le h2 (show 0 ≤ q from abs_nonneg _)
  have ht := Real.rpow_le_rpow hl.le (h1.trans h2) (show 0 ≤ q from abs_nonneg _)
  have hsq : 2 * (C * Real.log N ^ q) + 3 ≤
      (upperCost p C * Real.log n ^ |1/2 - 1/p|)^2 := by
    rw [mul_pow, he, upperCost, Real.sq_sqrt (by positivity), add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC.le) (by norm_num)
    · calc
        3 = (3 / Real.log 2 ^ q) * Real.log 2 ^ q := (div_mul_cancel₀ _ hu.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  refine ⟨?_, hsq⟩
  have hpos := Real.rpow_pos_of_pos hN0 q
  have hU := upperCost_pos p hC
  apply (sq_le_sq₀ zero_le_one (by positivity)).mp
  linarith only [hsq, mul_pos hC hpos]

end Lewis.Bridge
