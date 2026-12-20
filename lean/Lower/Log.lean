import Mathlib

/-! A common dyadic depth for both families of witnesses. -/

noncomputable section
namespace Lewis.Bridge

def lowerCost (p : ℝ) := Real.exp (-1/p) / (2 * Real.log 8) ^ |1/2 - 1/p|

theorem lowerCost_pos (p : ℝ) : 0 < lowerCost p := by
  have h : 0 < Real.log 8 := Real.log_pos (by norm_num)
  unfold lowerCost
  positivity

theorem cost_log (p : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    lowerCost p * Real.log n ^ |1/2 - 1/p| ≤
      Real.exp (-1/p) * ((max 1 (Nat.log 8 n) : ℕ) : ℝ) ^ |1/2 - 1/p| := by
  let k := Nat.log 8 n
  let m := max 1 k
  have hmk : k+1 ≤ m*2 := by unfold m; omega
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn' : (n:ℝ) ≤ (8:ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 8) n).le
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl : Real.log n ≤ (2 * Real.log 8) * (m:ℝ) := by
    have ht := Real.log_le_log (zero_lt_one.trans hn1) hn'
    rw [Real.log_pow] at ht
    have hm : ((k+1:ℕ):ℝ) ≤ m * (2:ℝ) := by exact_mod_cast hmk
    linarith only [ht, mul_le_mul_of_nonneg_right hm h8.le]
  let q := |1/2 - 1/p|
  have hp : 0 < (2 * Real.log 8)^q := by positivity
  have hpow := Real.rpow_le_rpow (Real.log_pos hn1).le hl (show 0 ≤ q from abs_nonneg _)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  calc
    _ ≤ lowerCost p * ((2 * Real.log 8)^q * (m:ℝ)^q) :=
      mul_le_mul_of_nonneg_left hpow (lowerCost_pos p).le
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun z : ℝ => z * (m:ℝ)^q) (div_mul_cancel₀ (Real.exp (-1/p)) hp.ne')

theorem depth_card {n k : ℕ} (hn : 2 ≤ n) (he : k = Nat.log 8 n) (hk : 0 < k) :
    2 ^ k ≤ n ∧ 2 * 4 ^ k ≤ n := by
  have h8 : 8 ^ k ≤ n := he.symm ▸ Nat.pow_log_le_self 8 (show n ≠ 0 by omega)
  refine ⟨(Nat.pow_le_pow_left (by decide : 2 ≤ 8) k).trans h8, ?_⟩
  refine le_trans ?_ h8
  rw [show (8:ℕ) = 2*4 from rfl, mul_pow]
  exact Nat.mul_le_mul_right _ (by simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k from hk)))

end Lewis.Bridge
