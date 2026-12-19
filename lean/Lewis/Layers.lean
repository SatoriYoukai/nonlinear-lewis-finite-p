import Mathlib

/-! The two scalar integrals in §2 of the finite-exponent argument. -/

open MeasureTheory Set

namespace Lewis

private lemma layer_step {x : ℝ} (hx : 0 < x) (r : ℝ) :
    x * x ^ (r - 1) = x ^ r := by
  rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]

private lemma layer_step_sq {x : ℝ} (hx : 0 < x) (r : ℝ) :
    x ^ 2 * x ^ (r - 2) = x ^ r := by
  rw [sq, mul_assoc, show r - 2 = r - 1 - 1 by ring, layer_step hx, layer_step hx]

private lemma layer_initial {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioc 0 b) ∧
    (∫ t in Ioc (0 : ℝ) b, t ^ (p - 1)) = b ^ p / p := by
  have he : -1 < p - 1 := by linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' he), ?_⟩
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl he),
    sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]

private lemma layer_zero {f : ℝ → ℝ} (h : EqOn f (fun _ => 0) (Ioi 0)) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) = 0 := by
  refine ⟨integrableOn_zero.congr_fun h.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_zero]

/-- Attach the common tail to either initial integral. -/
private lemma layer_join (q a : ℝ) (ha : 0 < |a|) (hq' : q < 2)
    {f g : ℝ → ℝ} {v w : ℝ}
    (hg : IntegrableOn g (Ioc 0 |a|) ∧ (∫ t in Ioc (0 : ℝ) |a|, g t) = v)
    (h₁ : EqOn f g (Ioc 0 |a|))
    (h₂ : EqOn f (fun t => a ^ 2 * t ^ (q - 3)) (Ioi |a|))
    (hw : v + |a| ^ q / (2 - q) = w) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) = w := by
  have he : q - 3 < -1 := by linarith
  have hi₁ := hg.1.congr_fun h₁.symm measurableSet_Ioc
  have ht : IntegrableOn (fun t : ℝ => a ^ 2 * t ^ (q - 3)) (Ioi |a|) :=
    (integrableOn_Ioi_rpow_of_lt he ha).integrable.const_mul _
  have hi₂ := ht.congr_fun h₂.symm measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨hi₁.union hi₂, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
    setIntegral_congr_fun measurableSet_Ioc h₁, hg.2,
    setIntegral_congr_fun measurableSet_Ioi h₂, integral_const_mul,
    integral_Ioi_rpow_of_lt he ha, show q - 3 + 1 = q - 2 by ring,
    ← mul_div_assoc, mul_neg, ← sq_abs a, layer_step_sq ha,
    show q - 2 = -(2 - q) by ring, neg_div_neg_eq, hw]

/-- The left-hand layer in the obstacle inequality. -/
theorem layer_min (q a : ℝ) (hq : 1 < q) (hq' : q < 2) :
    IntegrableOn (fun t : ℝ => min (t ^ 2) (a ^ 2) * t ^ (q - 3)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), min (t ^ 2) (a ^ 2) * t ^ (q - 3)) =
      (2 / (q * (2 - q))) * |a| ^ q := by
  have hq₀ : 0 < q := by linarith
  by_cases hz : a = 0
  · subst a
    rw [abs_zero, Real.zero_rpow hq₀.ne', mul_zero]
    apply layer_zero
    intro t _
    simp [min_eq_right (sq_nonneg t)]
  have ha := abs_pos.mpr hz
  refine layer_join q a ha hq' (layer_initial hq₀ ha.le) ?_ ?_ ?_
  · intro t ht
    have hle : t ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs a]
      exact (sq_le_sq₀ ht.1.le ha.le).mpr ht.2
    change min (t ^ 2) (a ^ 2) * t ^ (q - 3) = t ^ (q - 1)
    rw [min_eq_left hle, show q - 3 = q - 1 - 2 by ring, layer_step_sq ht.1]
  · intro t ht
    have ht' := mem_Ioi.mp ht
    have hle : a ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs a]
      exact (sq_le_sq₀ ha.le (ha.trans ht').le).mpr ht'.le
    change min (t ^ 2) (a ^ 2) * t ^ (q - 3) = a ^ 2 * t ^ (q - 3)
    rw [min_eq_right hle]
  · have hd : 0 < 2 - q := by linarith
    field_simp
    ring

/-- The integrated gain obtained from the clipped obstacle. -/
theorem layer_gain (q a : ℝ) (hq : 1 < q) (hq' : q < 2) :
    IntegrableOn (fun t : ℝ => (a ^ 2 - (max (|a| - t) 0) ^ 2) * t ^ (q - 3)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (a ^ 2 - (max (|a| - t) 0) ^ 2) * t ^ (q - 3)) =
      (2 / (q * (q - 1) * (2 - q))) * |a| ^ q := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := by linarith
  by_cases hz : a = 0
  · subst a
    simp only [abs_zero, Real.zero_rpow hq₀.ne', mul_zero]
    apply layer_zero
    intro t ht
    simp [max_eq_right (neg_nonpos.mpr (mem_Ioi.mp ht).le)]
  have ha := abs_pos.mpr hz
  have hA := layer_initial hq₁ ha.le
  have hB := layer_initial hq₀ ha.le
  have hC := hA.1.integrable.const_mul (2 * |a|)
  have hg :
      IntegrableOn (fun t : ℝ => 2 * |a| * t ^ (q - 1 - 1) - t ^ (q - 1)) (Ioc 0 |a|) ∧
      (∫ t in Ioc (0 : ℝ) |a|, 2 * |a| * t ^ (q - 1 - 1) - t ^ (q - 1)) =
        2 * (|a| ^ q) / (q - 1) - |a| ^ q / q := by
    refine ⟨hC.sub hB.1.integrable, ?_⟩
    rw [integral_sub hC hB.1.integrable, integral_const_mul, hA.2, hB.2,
      ← mul_div_assoc, mul_assoc, layer_step ha]
  refine layer_join q a ha hq' hg ?_ ?_ ?_
  · intro t ht
    change (a ^ 2 - (max (|a| - t) 0) ^ 2) * t ^ (q - 3) =
      2 * |a| * t ^ (q - 1 - 1) - t ^ (q - 1)
    rw [max_eq_left (sub_nonneg.mpr ht.2), ← sq_abs a]
    have h₁ : t * t ^ (q - 3) = t ^ (q - 1 - 1) := by
      rw [show q - 3 = q - 1 - 1 - 1 by ring, layer_step ht.1]
    have h₂ : t ^ 2 * t ^ (q - 3) = t ^ (q - 1) := by
      rw [show q - 3 = q - 1 - 2 by ring, layer_step_sq ht.1]
    rw [← h₁, ← h₂]
    ring
  · intro t ht
    change (a ^ 2 - (max (|a| - t) 0) ^ 2) * t ^ (q - 3) = a ^ 2 * t ^ (q - 3)
    rw [max_eq_right (sub_nonpos.mpr (mem_Ioi.mp ht).le)]
    ring
  · have hd : 0 < 2 - q := by linarith
    field_simp
    ring

end Lewis
