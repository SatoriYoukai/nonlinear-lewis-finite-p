import Lower.Log
import Lower.Transfer
import Lower.Cube
import Lower.Rate

/-! Sharp distortion at fixed finite exponents above one, together with
the lower bound at one. The sharp upper bound at one is outside this library. -/

noncomputable section
namespace Lewis.Bridge

theorem distortion_lower (p : ℝ) (hp : 1 ≤ p) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 2 ≤ n →
      b * Real.log n ^ |1 / 2 - 1 / p| ≤ c₂n p n := by
  refine ⟨lowerCost p, lowerCost_pos p, ?_⟩
  intro n hn
  have he : Real.exp (-1/p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (zero_le_one.trans hp))
  refine (cost_log p hn).trans ?_
  by_cases hk : Nat.log 8 n = 0
  · rw [hk, max_eq_left (by norm_num : (0:ℕ) ≤ 1), Nat.cast_one, Real.one_rpow, mul_one]
    exact he.trans (one_le_distortion hp hn)
  have hpos := Nat.pos_of_ne_zero hk
  rw [max_eq_right hpos]
  have hcard := depth_card hn rfl hpos
  rcases le_or_gt p 2 with h | h
  · have hh := hard_le hp (cube hp h _ hpos) hcard.1
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) he).trans hh
  · exact hard_le hp (diamond h _ hpos) hcard.2

/-- The matching estimates are simultaneous for all n and use constants
depending only on the fixed real exponent p. -/
theorem distortion_sharp (p : ℝ) (hp : 1 < p) :
    ∃ b A : ℝ, 0 < b ∧ b ≤ A ∧ ∀ n : ℕ, 2 ≤ n →
      b * Real.log n ^ |1 / 2 - 1 / p| ≤ c₂n p n ∧
      c₂n p n ≤ A * Real.log n ^ |1 / 2 - 1 / p| := by
  obtain ⟨b, hb, hlo⟩ := distortion_lower p hp.le
  obtain ⟨A, _, hhi⟩ := distortion_upper p hp
  refine ⟨b, max b A, hb, le_max_left _ _, ?_⟩
  intro n hn
  have hlog : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n from hn))
  exact ⟨hlo n hn, (hhi n hn).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog.le _))⟩

end Lewis.Bridge
