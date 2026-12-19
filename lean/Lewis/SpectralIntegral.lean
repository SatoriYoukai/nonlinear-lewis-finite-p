import Mathlib

/-! The scalar resolvent integral, including the zero eigenvalue. -/

noncomputable section
open MeasureTheory Set

namespace Lewis

theorem spectral_integral (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => a / (1 + t ^ 2 * a)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), a / (1 + t ^ 2 * a)) = (Real.pi / 2) * Real.sqrt a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr h
  have he (t : ℝ) : a / (1 + t ^ 2 * a) = a * (1 + (t * Real.sqrt a) ^ 2)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt ha, div_eq_mul_inv]
  simp only [he]
  constructor
  · exact ((integrable_inv_one_add_sq.comp_mul_right' hs.ne').const_mul a).integrableOn
  · rw [integral_const_mul, integral_comp_mul_right_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 hs,
      zero_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul,
      ← mul_assoc]
    have hc : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by
      rw [← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt ha]
    rw [hc, mul_comm]

end Lewis
