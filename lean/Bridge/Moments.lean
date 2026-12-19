import Bridge.Defs

/-! Interpolation of the edge moments in §6 on the finite space of ordered pairs. -/

namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B σ d : V → V → ℝ} {p r : ℝ}

/-- Weighted Hölder with weights Bᵢⱼ σᵢⱼ². No division by their total mass is needed. -/
theorem moment_interp (hb : ∀ i j, 0 ≤ B i j) (_hσ : Valid B σ)
    (hs : ∀ i j, 0 ≤ σ i j) (hd : ∀ i j, 0 ≤ d i j)
    (hp : 0 < p) (hr : p < r) :
    moments B σ d p ≤ (moments B σ d r) ^ (p / r) * (mass B σ) ^ (1 - p / r) := by
  let w : V × V → ℝ := fun e => B e.1 e.2 * σ e.1 e.2 ^ 2
  let f : V × V → ℝ := fun e => (d e.1 e.2 / σ e.1 e.2) ^ p
  have hw : ∀ e, 0 ≤ w e := fun e => mul_nonneg (hb _ _) (sq_nonneg _)
  have hf : ∀ e, 0 ≤ f e := fun e =>
    Real.rpow_nonneg (div_nonneg (hd _ _) (hs _ _)) _
  have he : ∀ e : V × V, f e ^ (r / p) = (d e.1 e.2 / σ e.1 e.2) ^ r := by
    intro e
    unfold f
    rw [← Real.rpow_mul (div_nonneg (hd _ _) (hs _ _)), mul_div_cancel₀ _ hp.ne']
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ
    ((one_le_div hp).mpr hr.le) w f hw hf
  simp only [he, inv_div, Fintype.sum_prod_type] at h
  rw [mul_comm ((moments B σ d r) ^ (p / r))]
  exact h

/-- At exponent two the length cancels on every edge of positive weight. -/
theorem moments_two (hb : ∀ i j, 0 ≤ B i j) (hσ : Valid B σ)
    (_hs : ∀ i j, 0 ≤ σ i j) (_hd : ∀ i j, 0 ≤ d i j) :
    moments B σ d 2 = mass B d := by
  unfold moments mass
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases (hb i j).eq_or_lt with hz | hpos
  · rw [← hz, zero_mul, zero_mul, zero_mul]
  · rw [Real.rpow_two, div_pow, mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero 2 (hσ i j hpos).ne')]

end Lewis.Bridge
