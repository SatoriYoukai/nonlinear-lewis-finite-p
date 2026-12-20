import Mathlib

/-! Integrating the distribution bound in §5 using the squared threshold. -/

open MeasureTheory Set

namespace Lewis.Bridge

private theorem synth_layer {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (d : ℝ) :
    IntegrableOn (fun t : ℝ => (if t < b then d else 0) * t ^ (q - 1)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (if t < b then d else 0) * t ^ (q - 1)) = d * b ^ q / q := by
  have he : -1 < q - 1 := by linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ (q - 1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' he)
  have heq : (fun t : ℝ => (if t < b then d else 0) * t ^ (q - 1)) =
      (Iio b).indicator (fun t => d * t ^ (q - 1)) := by
    funext t
    simp only [Set.indicator, mem_Iio, ite_mul, zero_mul]
  rw [heq, integrableOn_indicator_iff measurableSet_Iio, inter_comm (Iio b) (Ioi 0),
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  refine ⟨(hi.mono_set Ioo_subset_Ioc_self).integrable.const_mul d, ?_⟩
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl he),
    sub_add_cancel, Real.zero_rpow hq.ne', sub_zero, mul_div_assoc]

private theorem synth_layers {E : Type*} [Fintype E] (w b : E → ℝ)
    {q : ℝ} (hq : 0 < q) (hb : ∀ e, 0 ≤ b e) :
    IntegrableOn (fun t : ℝ => (∑ e, if t < b e then w e else 0) * t ^ (q - 1)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (∑ e, if t < b e then w e else 0) * t ^ (q - 1)) =
        (∑ e, w e * b e ^ q) / q := by
  let f (e : E) (t : ℝ) := (if t < b e then w e else 0) * t ^ (q - 1)
  have hf (e : E) : Integrable (f e) (volume.restrict (Ioi 0)) :=
    (synth_layer hq (hb e) (w e)).1
  simp only [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (f := f) (fun e _ => hf e), ?_⟩
  rw [integral_finsetSum _ (f := f) (fun e _ => hf e), Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => (synth_layer hq (hb e) (w e)).2

/-- Distribution control at all positive thresholds implies a moment bound.
The right-hand side uses the same function both as cutoff and majorant. -/
theorem synth_integrate {E V : Type*} [Fintype E] [Fintype V]
    (ν z : E → ℝ) (π θ : V → ℝ) {q L : ℝ} (hq : 1 < q)
    (hz : ∀ e, 0 ≤ z e) (hθ : ∀ x, 0 ≤ θ x)
    (hlevel : ∀ t : ℝ, 0 < t →
      (∑ e, if t < z e then ν e else 0) * t ≤
        L * (∑ x, if t < θ x then π x * θ x else 0)) :
    (∑ e, ν e * z e ^ q) ≤ (q / (q - 1) * L) * (∑ x, π x * θ x ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have left := synth_layers ν z hq0 hz
  have right := synth_layers (fun x => π x * θ x) θ hq1 hθ
  have hm := setIntegral_mono_on left.1 (right.1.integrable.const_mul L) measurableSet_Ioi
    (fun t ht => by
      have ht0 : 0 < t := ht
      have h := mul_le_mul_of_nonneg_right (hlevel t ht0)
        (Real.rpow_nonneg ht0.le (q - 1 - 1))
      rw [mul_assoc, mul_comm t, ← Real.rpow_add_one ht0.ne', sub_add_cancel,
        mul_assoc L] at h
      exact h)
  rw [left.2, integral_const_mul, right.2] at hm
  have he (x : V) : π x * θ x * θ x ^ (q - 1) = π x * θ x ^ q := by
    rw [mul_assoc, mul_comm (θ x), ← Real.rpow_add_one' (hθ x)
      (show q - 1 + 1 ≠ 0 by simpa using hq0.ne'), sub_add_cancel]
  simp only [he] at hm
  refine ((div_le_iff₀ hq0).mp hm).trans_eq ?_
  ring

end Lewis.Bridge
