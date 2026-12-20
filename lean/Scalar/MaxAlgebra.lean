import Bridge.Defs

/-! Young's inequality in the two forms used for the finite maximal estimate. -/

noncomputable section
namespace Lewis.Bridge

variable {p q : ℝ} {Ω : Type*} [Fintype Ω]

theorem max_young (hpq : Real.HolderConjugate p q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ (p - 1) ≤ x ^ p * p⁻¹ + y ^ p * q⁻¹ := by
  have h := Real.young_inequality_of_nonneg hx (Real.rpow_nonneg hy (p - 1)) hpq
  rw [← Real.rpow_mul hy, hpq.sub_one_mul_conj, div_eq_mul_inv, div_eq_mul_inv] at h
  exact h

/-- Bound the increment of the running maximum using its new value. -/
theorem max_advance (hpq : Real.HolderConjugate p q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (max x y) ^ p - y ^ p ≤ q * x * ((max x y) ^ (p - 1) - y ^ (p - 1)) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    simp
  rw [max_eq_left h, mul_assoc, ← div_le_iff₀' hpq.symm.pos, div_eq_mul_inv, mul_sub]
  have he := Real.rpow_add_of_nonneg hx zero_le_one hpq.sub_one_pos.le
  rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at he
  rw [← he]
  linarith only [max_young hpq hx hy, congrArg (fun z : ℝ => x ^ p * z)
    hpq.inv_add_inv_eq_one]

/-- Absorb the conjugate-power term without dividing by a possibly zero norm. -/
theorem max_absorb {μ f g : Ω → ℝ} (hpq : Real.HolderConjugate p q)
    (hμ : ∀ i, 0 ≤ μ i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h : vert μ p f ≤ ∑ i, μ i * g i * f i ^ (p - 1)) :
    vert μ p f ≤ vert μ p g := by
  have hb : vert μ p f ≤ vert μ p g * p⁻¹ + vert μ p f * q⁻¹ := by
    refine h.trans ?_
    unfold vert
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_of_nonneg (hg i), abs_of_nonneg (hf i)]
    linarith only [mul_le_mul_of_nonneg_left (max_young hpq (hg i) (hf i)) (hμ i)]
  apply le_of_mul_le_mul_right _ hpq.inv_pos
  linarith only [hb, congrArg (fun z : ℝ => vert μ p f * z) hpq.inv_add_inv_eq_one]

end Lewis.Bridge
