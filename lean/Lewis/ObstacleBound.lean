import Lewis.ObstacleKKT
import Lewis.Layers

/-! Integration of the obstacle truncation over all positive thresholds.
The double sum runs over both orientations of an edge. -/

noncomputable section
open MeasureTheory Set

namespace Lewis

variable {V : Type*} [Fintype V]

private theorem integrate_layers (d a : V → ℝ) (l : ℝ → ℝ → ℝ) (c q : ℝ)
    (hl : ∀ x, IntegrableOn (fun t => l x t * t ^ (q-3)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), l x t * t ^ (q-3)) = c * |x| ^ q) :
    IntegrableOn (fun t => (∑ i, d i * l (a i) t) * t ^ (q-3)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (∑ i, d i * l (a i) t) * t ^ (q-3)) =
        c * (∑ i, d i * |a i| ^ q) := by
  let f (i : V) (t : ℝ) := d i * (l (a i) t * t ^ (q-3))
  have hf (i : V) : Integrable (f i) (volume.restrict (Ioi 0)) :=
    (hl (a i)).1.integrable.const_mul _
  have he (t : ℝ) : (∑ i, d i * l (a i) t) * t ^ (q-3) = ∑ i, f i t := by
    simp only [f, Finset.sum_mul, mul_assoc]
  simp only [he]
  refine ⟨integrable_finsetSum _ (f := f) (fun i _ => hf i), ?_⟩
  rw [integral_finsetSum _ (f := f) (fun i _ => hf i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [integral_const_mul, (hl (a i)).2, mul_left_comm]

/-- Equation (2) with the finite-dimensional obstacle certificates as input. -/
theorem obstacle_bound {B D ρ : V → V → ℝ} {π f h : V → ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hDs : ∀ i j, D i j = D j i)
    (hρ : ∀ i j, 0 < D i j → 0 < ρ i j) (hρs : ∀ i j, ρ i j = ρ j i)
    (hπ : ∀ i, 0 < π i) (hdom : Dominates B D)
    (hrow : ∀ i, ∑ j, D i j * ρ i j ^ 2 ≤ π i)
    (hcert : ∀ t : ℝ, 0 < t → ∃ u b, ObstacleCert B π f h t u b)
    {q : ℝ} (hq : 1 < q) (hq' : q < 2) :
    (∑ i, ∑ j, D i j * ρ i j ^ 2 * |(f i - f j) / ρ i j| ^ q) ≤
      4 / (q-1) * (∑ i, π i * |h i| ^ q) := by
  have left := integrate_layers (V := V × V)
    (fun p => D p.1 p.2 * ρ p.1 p.2 ^ 2) (fun p => (f p.1 - f p.2) / ρ p.1 p.2)
    (fun a t => min (t^2) (a^2)) (2 / (q * (2-q))) q (fun a => layer_min q a hq hq')
  simp only [Fintype.sum_prod_type] at left
  have right := integrate_layers π h (fun a t => a^2 - (max (|a| - t) 0)^2)
    (2 / (q * (q-1) * (2-q))) q (fun a => layer_gain q a hq hq')
  have hm := setIntegral_mono_on left.1 (right.1.integrable.const_mul 4) measurableSet_Ioi
    (fun t ht => by
      rw [← mul_assoc (4 : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (obstacle_truncation hD hDs hρ hρs hπ hdom hrow hcert t ht)
        (Real.rpow_nonneg (le_of_lt ht) _))
  rw [left.2, integral_const_mul, right.2] at hm
  have hp : 0 < q := by linarith
  have hp' : 0 < 2 - q := by linarith
  have hm' : 0 < q-1 := by linarith
  apply (mul_le_mul_iff_right₀ (show 0 < 2 / (q * (2-q)) by positivity)).mp
  refine hm.trans_eq ?_
  field_simp

/-- The obstacle estimate for a graph square root satisfying the pairing conditions. -/
theorem obstacle_operator_bound {B D ρ : V → V → ℝ} {π : V → ℝ}
    {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)} (hH : ObstacleOperator B π H)
    (hD : ∀ i j, 0 ≤ D i j) (hDs : ∀ i j, D i j = D j i)
    (hρ : ∀ i j, 0 < D i j → 0 < ρ i j) (hρs : ∀ i j, ρ i j = ρ j i)
    (hπ : ∀ i, 0 < π i) (hdom : Dominates B D)
    (hrow : ∀ i, ∑ j, D i j * ρ i j ^ 2 ≤ π i)
    {q : ℝ} (hq : 1 < q) (hq' : q < 2) (f : V → ℝ) :
    (∑ i, ∑ j, D i j * ρ i j ^ 2 * |(f i - f j) / ρ i j| ^ q) ≤
      4 / (q-1) * (∑ i, π i * |H f i| ^ q) :=
  obstacle_bound hD hDs hρ hρs hπ hdom hrow (obstacle_certificate hπ hH f) hq hq'

end Lewis
