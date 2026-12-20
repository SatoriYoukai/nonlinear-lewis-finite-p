import Mathlib

/-! Bookkeeping for the four recursive subconfigurations of a diamond. -/

namespace Lewis.Bridge

theorem diamond_numeric (k : ℕ) (R L δ z x y a b c d : ℝ)
    (hr : 1 ≤ R) (hquad : x ^ 2 + y ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)
    (hy : (δ * z) ^ 2 ≤ y ^ 2)
    (ha : a ^ 2 + (k : ℝ) * δ ^ 2 * (R * z ^ 2 / 4) ≤ R ^ k * L ^ 2 * (R * z ^ 2 / 4))
    (hb : b ^ 2 + (k : ℝ) * δ ^ 2 * (R * z ^ 2 / 4) ≤ R ^ k * L ^ 2 * (R * z ^ 2 / 4))
    (hc : c ^ 2 + (k : ℝ) * δ ^ 2 * (R * z ^ 2 / 4) ≤ R ^ k * L ^ 2 * (R * z ^ 2 / 4))
    (hd : d ^ 2 + (k : ℝ) * δ ^ 2 * (R * z ^ 2 / 4) ≤ R ^ k * L ^ 2 * (R * z ^ 2 / 4)) :
    x ^ 2 + ((k + 1 : ℕ) : ℝ) * δ ^ 2 * z ^ 2 ≤ R ^ (k+1) * L ^ 2 * z ^ 2 := by
  rw [Nat.cast_succ, pow_succ R k]
  have hgain := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (k : ℝ) * δ ^ 2 * z ^ 2)
  linarith only [hquad, hy, ha, hb, hc, hd, hgain]

theorem diamond_union {α : Type*} [DecidableEq α] (k : ℕ) (A B C D : Finset α)
    (ha : A.card ≤ 2 * 4 ^ k) (hb : B.card ≤ 2 * 4 ^ k)
    (hc : C.card ≤ 2 * 4 ^ k) (hd : D.card ≤ 2 * 4 ^ k) :
    ((A ∪ B) ∪ (C ∪ D)).card ≤ 2 * 4 ^ (k+1) := by
  rw [pow_succ]
  have h₁ := Finset.card_union_le A B
  have h₂ := Finset.card_union_le C D
  have h₃ := Finset.card_union_le (A ∪ B) (C ∪ D)
  omega

end Lewis.Bridge
