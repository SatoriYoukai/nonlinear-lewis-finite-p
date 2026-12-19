import Bridge.Preimage
import Bridge.Center

/-! Finite weighted duality using the norming functional of H f. -/

noncomputable section
namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B σ : V → V → ℝ} {π : V → ℝ}
variable {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {p q C : ℝ}

private def dualValue (p x : ℝ) : ℝ :=
  if 0 ≤ x then |x| ^ (p - 1) else -(|x| ^ (p - 1))

private theorem dual_mul (hpq : Real.HolderConjugate p q) (x : ℝ) :
    x * dualValue p x = |x| ^ p := by
  calc
    _ = |x| * |x| ^ (p - 1) := by
      unfold dualValue
      by_cases hx : 0 ≤ x
      · rw [if_pos hx, abs_of_nonneg hx]
      · rw [if_neg hx, mul_neg, ← neg_mul, abs_of_neg (lt_of_not_ge hx)]
    _ = _ := by
      have he := Real.rpow_add_of_nonneg (abs_nonneg x) zero_le_one hpq.sub_one_pos.le
      rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at he
      exact he.symm

private theorem dual_power (hpq : Real.HolderConjugate p q) (x : ℝ) :
    |dualValue p x| ^ q = |x| ^ p := by
  have ha : |dualValue p x| = |x| ^ (p - 1) := by
    unfold dualValue
    split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p - 1))]
  rw [ha, ← Real.rpow_mul (abs_nonneg x), hpq.sub_one_mul_conj]

private theorem dual_cancel (hpq : Real.HolderConjugate p q) (hc : 0 < C)
    {Y E : ℝ} (hy : 0 ≤ Y) (he : 0 ≤ E)
    (h : Y ≤ E ^ (1 / p) * (C * (2 ^ q * Y)) ^ (1 / q)) :
    Y ≤ dualCost p q C * E := by
  unfold dualCost
  simp only [one_div] at h ⊢
  rcases hy.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have ht : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
  rw [Real.mul_rpow hc.le (mul_nonneg ht hy), Real.mul_rpow ht hy,
    Real.rpow_rpow_inv (by norm_num : (0 : ℝ) ≤ 2) hpq.symm.ne_zero] at h
  have hm : Y ^ p⁻¹ ≤ (2 * C ^ q⁻¹) * E ^ p⁻¹ := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz q⁻¹)
    calc
      _ = Y := by rw [← Real.rpow_add hz, hpq.inv_add_inv_eq_one, Real.rpow_one]
      _ ≤ E ^ p⁻¹ * (C ^ q⁻¹ * (2 * Y ^ q⁻¹)) := h
      _ = _ := by ring
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hy _) hm hpq.pos.le
  rw [Real.rpow_inv_rpow hy hpq.ne_zero,
    Real.mul_rpow (by positivity : 0 ≤ 2 * C ^ q⁻¹) (Real.rpow_nonneg he _),
    Real.rpow_inv_rpow he hpq.ne_zero] at hr
  exact hr

theorem duality [Nonempty V] (hH : ObstacleOperator B π H)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hπ : ∀ i, 0 < π i) (hσ : Valid B σ) (hpq : Real.HolderConjugate p q)
    (hc : 0 < C) (hf : Forward B σ π H q C) :
    Reverse B σ π H p (dualCost p q C) := by
  intro f
  let v : V → ℝ := fun i => dualValue p (H f i)
  have hv : vert π q v = vert π p (H f) := by
    unfold vert
    simp only [v, dual_power hpq]
  have hy : 0 ≤ vert π p (H f) :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hπ i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have he (r : ℝ) (u : V → ℝ) : 0 ≤ edge B σ r u :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hb i j) (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨g, hg⟩ := centered_preimage hH hb hb' hπ v
  have hpair : obsPair π (H f) (H g) = vert π p (H f) := by
    unfold obsPair
    simp only [hg, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, orthogonal_const hH hπ f, zero_mul, sub_zero]
    unfold vert
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, show H f i * v i = _ from dual_mul hpq (H f i)]
  have hgq : edge B σ q g ≤ C * (2 ^ q * vert π p (H f)) := by
    refine (hf g).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    rw [funext hg, ← hv]
    exact center_le hπ hpq.symm.lt v
  refine dual_cancel hpq hc hy (he p f) ?_
  calc
    _ ≤ 2 * obsPair π (H f) (H g) := by rw [hpair]; linarith
    _ = ∑ i, ∑ j, B i j * (f i - f j) * (g i - g j) := polar hH f g
    _ ≤ edge B σ p f ^ (1 / p) * edge B σ q g ^ (1 / q) := edge_holder hb hσ hpq f g
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (he q g) hgq (one_div_nonneg.mpr hpq.symm.pos.le))
      (Real.rpow_nonneg (he p f) _)

end Lewis.Bridge
