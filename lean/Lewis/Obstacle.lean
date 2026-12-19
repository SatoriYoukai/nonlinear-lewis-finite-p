import Lewis.Defs

/-! The finite-graph obstacle estimate in §2. Both orientations of each edge
are included, so the factor before the scalar truncation is four. -/

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]

/-- The certificate extracted from the minimizer at level `t`. -/
structure ObstacleCert (B : V → V → ℝ) (π f h : V → ℝ) (t : ℝ)
    (u b : V → ℝ) : Prop where
  bound : ∀ i, |b i| ≤ t
  active : ∀ i, u i ≠ 0 → |b i| = t
  pairing : 0 ≤ ∑ i, π i * b i * (h i - b i)
  residual : energy B (f - u) = 2 * ∑ i, π i * b i ^ 2

private lemma obstacleScalar {x b t : ℝ} (hb : |b| ≤ t) :
    b ^ 2 + 2 * b * (x - b) ≤ x ^ 2 - (max (|x| - t) 0) ^ 2 := by
  have hm : max (|x| - t) 0 ≤ |x - b| :=
    max_le ((sub_le_sub_left hb _).trans (abs_sub_abs_le_abs_sub x b)) (abs_nonneg _)
  have hs := (sq_le_sq₀ (le_max_right _ 0) (abs_nonneg _)).mpr hm
  rw [sq_abs] at hs
  linarith only [hs]

private lemma obstacleVertexSum {B : V → V → ℝ} {π f h u b : V → ℝ} {t : ℝ}
    (hπ : ∀ i, 0 < π i) (hc : ObstacleCert B π f h t u b) :
    (∑ i, π i * b i ^ 2) ≤ ∑ i, π i * (h i ^ 2 - (max (|h i| - t) 0) ^ 2) := by
  calc
    _ ≤ (∑ i, π i * b i ^ 2) + 2 * (∑ i, π i * b i * (h i - b i)) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hc.pairing)
    _ ≤ _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left
        (obstacleScalar (x := h i) (hc.bound i)) (hπ i).le]

private lemma obstacleEdge {d r t x y a c v w : ℝ} (hd : 0 ≤ d) (hr : 0 < d → 0 < r)
    (ha : a ≠ 0 → |v| = t) (hc : c ≠ 0 → |w| = t) :
    d * r ^ 2 * min (t ^ 2) (((x - y) / r) ^ 2) ≤
      d * ((x - a) - (y - c)) ^ 2 + d * r ^ 2 * v ^ 2 + d * r ^ 2 * w ^ 2 := by
  rcases hd.eq_or_lt with he | hp
  · rw [← he]
    simp
  have hl := mul_le_mul_of_nonneg_left (min_le_left (t ^ 2) (((x - y) / r) ^ 2))
    (mul_nonneg hd (sq_nonneg r))
  have he0 := mul_nonneg hd (sq_nonneg ((x - a) - (y - c)))
  have hv := mul_nonneg (mul_nonneg hd (sq_nonneg r)) (sq_nonneg v)
  have hw := mul_nonneg (mul_nonneg hd (sq_nonneg r)) (sq_nonneg w)
  by_cases hu : a = 0
  · by_cases hk : c = 0
    · have hq := mul_le_mul_of_nonneg_left (min_le_right (t ^ 2) (((x - y) / r) ^ 2))
        (mul_nonneg hd (sq_nonneg r))
      rw [show d * r ^ 2 * (((x - y) / r) ^ 2) = d * (x - y) ^ 2 by
        field_simp [(hr hp).ne']] at hq
      rw [hu, hk, sub_zero, sub_zero]
      exact (hq.trans (le_add_of_nonneg_right hv)).trans (le_add_of_nonneg_right hw)
    · conv_rhs at hl => rw [← hc hk, sq_abs]
      exact hl.trans (le_add_of_nonneg_left (add_nonneg he0 hv))
  · conv_rhs at hl => rw [← ha hu, sq_abs]
    exact (hl.trans (le_add_of_nonneg_left he0)).trans (le_add_of_nonneg_right hw)

theorem obstacle_truncation {B D ρ : V → V → ℝ} {π f h : V → ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hDs : ∀ i j, D i j = D j i)
    (hρ : ∀ i j, 0 < D i j → 0 < ρ i j) (hρs : ∀ i j, ρ i j = ρ j i)
    (hπ : ∀ i, 0 < π i) (hdom : Dominates B D)
    (hrow : ∀ i, ∑ j, D i j * ρ i j ^ 2 ≤ π i)
    (hcert : ∀ t : ℝ, 0 < t → ∃ u b, ObstacleCert B π f h t u b) :
    ∀ t : ℝ, 0 < t →
      (∑ i, ∑ j, D i j * ρ i j ^ 2 * min (t ^ 2) (((f i - f j) / ρ i j) ^ 2)) ≤
        4 * (∑ i, π i * (h i ^ 2 - (max (|h i| - t) 0) ^ 2)) := by
  intro t ht
  obtain ⟨u, b, hc⟩ := hcert t ht
  have hleft : (∑ i, ∑ j, D i j * ρ i j ^ 2 * b i ^ 2) ≤ ∑ i, π i * b i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have hright : (∑ i, ∑ j, D i j * ρ i j ^ 2 * b j ^ 2) ≤ ∑ i, π i * b i ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hleft
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hDs j i, hρs j i]
  calc
    _ ≤ ∑ i, ∑ j, (D i j * ((f - u) i - (f - u) j) ^ 2 +
        D i j * ρ i j ^ 2 * b i ^ 2 + D i j * ρ i j ^ 2 * b j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact obstacleEdge (hD i j) (hρ i j) (hc.active i) (hc.active j)
    _ ≤ 4 * (∑ i, π i * b i ^ 2) := by
      simp only [Finset.sum_add_distrib]
      have he := (hdom (f - u)).trans_eq hc.residual
      unfold energy at he
      linarith only [he, hleft, hright]
    _ ≤ _ := mul_le_mul_of_nonneg_left (obstacleVertexSum hπ hc) (by norm_num)

end Lewis

