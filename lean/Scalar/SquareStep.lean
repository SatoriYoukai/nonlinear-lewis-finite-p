import Scalar.SquarePower

/-! Encode the two telescoping moment estimates in a single expression.
The term linear in y - x has mean zero when x is the previous value and
s is the quadratic variation up to that value. -/

noncomputable section

namespace Lewis.Bridge
namespace SqStep

def growth (a : ℝ) : ℝ := a * 2 ^ (a - 1)
def remainder (a : ℝ) : ℝ := 4 ^ a / 2

def potential (a s x : ℝ) : ℝ :=
  s ^ a - growth a * (s ^ (a - 1) * x ^ 2 + remainder a * (x ^ 2) ^ a)

def coefficient (a s x : ℝ) : ℝ :=
  -2 * growth a * x * (s ^ (a - 1) + remainder a * a * (x ^ 2) ^ (a - 1))

variable {a s t : ℝ}

theorem growth_pos (ha : 1 < a) : 0 < growth a := by
  unfold growth
  have := zero_lt_one.trans ha
  positivity

theorem rem_pos (a : ℝ) : 0 < remainder a := by
  unfold remainder
  positivity

theorem step (ha : 1 < a) (hs : 0 ≤ s) (x y : ℝ) :
    potential a (s + (y - x) ^ 2) y ≤
      potential a s x + (y - x) * coefficient a s x := by
  have hi : (s + (y - x) ^ 2) ^ a - s ^ a ≤
      growth a * (s ^ (a - 1) * (y - x) ^ 2 + ((y - x) ^ 2) ^ a) :=
    increment ha hs (sq_nonneg _)
  have hd : ((y - x) ^ 2) ^ a ≤ remainder a *
      ((y ^ 2) ^ a - (x ^ 2) ^ a - 2 * a * (x ^ 2) ^ (a - 1) * x * (y - x)) :=
    difference ha x y
  have hm := Real.rpow_le_rpow hs (le_add_of_nonneg_right (sq_nonneg (y - x)))
    (sub_nonneg.mpr ha.le)
  have hd' := mul_le_mul_of_nonneg_left hd (growth_pos ha).le
  have hm' := mul_le_mul_of_nonneg_left hm (mul_nonneg (growth_pos ha).le (sq_nonneg y))
  unfold potential coefficient
  linarith only [hi, hd', hm']

theorem initial (ha : 1 < a) (x : ℝ) : potential a 0 x ≤ 0 := by
  unfold potential
  rw [Real.zero_rpow (show a ≠ 0 by linarith), Real.zero_rpow (show a - 1 ≠ 0 by linarith),
    zero_mul, zero_add]
  exact sub_le_self _ (mul_nonneg (growth_pos ha).le
    (mul_nonneg (rem_pos a).le (Real.rpow_nonneg (sq_nonneg x) _)))

private theorem absorb (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2 * growth a * s ^ (a - 1) * t ≤
      s ^ a + 2 * growth a * (2 * growth a) ^ (a - 1) * t ^ a := by
  have hc : 0 < 2 * growth a := mul_pos zero_lt_two (growth_pos ha)
  rcases le_total s (2 * growth a * t) with h | h
  · have hu := Real.rpow_le_rpow hs h (sub_nonneg.mpr ha.le)
    rw [Real.mul_rpow hc.le ht] at hu
    have hv := mul_le_mul_of_nonneg_left hu (mul_nonneg hc.le ht)
    rw [← power_step ha ht]
    linarith only [hv, Real.rpow_nonneg hs a]
  · have hv := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs (a - 1))
    rw [power_step ha hs] at hv
    have ht' := mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hc.le (a - 1)))
      (Real.rpow_nonneg ht a)
    linarith only [hv, ht']

end SqStep

open SqStep

def squareConst (r : ℝ) : ℝ :=
  let a := r / 2
  2 * growth a * ((2 * growth a) ^ (a - 1) + remainder a)

theorem squareConst_pos {r : ℝ} (hr : 2 < r) : 0 < squareConst r := by
  have hc := growth_pos (show 1 < r / 2 by linarith)
  have hd := rem_pos (r / 2)
  simp only [squareConst]
  positivity

theorem SqStep.final_bound {r s : ℝ} (hr : 2 < r) (hs : 0 ≤ s) (x : ℝ) :
    s ^ (r / 2) ≤ 2 * potential (r / 2) s x + squareConst r * |x| ^ r := by
  have h := SqStep.absorb (show 1 < r / 2 by linarith) hs (sq_nonneg x)
  have hx : |x| ^ r = (x ^ 2) ^ (r / 2) := by
    calc
      _ = |x| ^ ((2 : ℝ) * (r / 2)) := by rw [show (2 : ℝ) * (r / 2) = r by ring]
      _ = _ := by rw [Real.rpow_mul (abs_nonneg x), Real.rpow_two, sq_abs]
  rw [hx]
  simp only [potential, squareConst]
  linarith only [h]

end Lewis.Bridge

