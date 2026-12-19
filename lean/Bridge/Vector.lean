import Bridge.Defs

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V W : Type*} [Fintype V] [Fintype W] {p : ℝ}

theorem sum_edge (B σ : V → V → ℝ) (hs : ∀ i j, 0 ≤ σ i j) (hp : 0 < p)
    (F : W → V → ℝ) :
    (∑ k, edge B σ p (F k)) = moments B σ (distP p F) p := by
  have hdist (i j : V) :
      distP p F i j ^ p = ∑ k, |F k i - F k j| ^ p := by
    have hsum : 0 ≤ ∑ k, |F k i - F k j| ^ p :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _
    unfold distP
    rw [← Real.rpow_mul hsum, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hratio (i j : V) :
      (∑ k, |(F k i - F k j) / σ i j| ^ p) = (distP p F i j / σ i j) ^ p := by
    have hd : 0 ≤ distP p F i j :=
      Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _) _
    calc
      _ = ∑ k, |F k i - F k j| ^ p / σ i j ^ p := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_div, abs_of_nonneg (hs i j), Real.div_rpow (abs_nonneg _) (hs i j)]
      _ = _ := by
        rw [← Finset.sum_div, Real.div_rpow hd (hs i j), hdist]
  unfold edge moments
  calc
    _ = ∑ i, ∑ j, ∑ k, B i j * σ i j ^ 2 * |(F k i - F k j) / σ i j| ^ p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, hratio]

theorem moments_self (B d : V → V → ℝ) (hp : 0 < p) :
    moments B d d p = mass B d := by
  unfold moments mass
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : d i j = 0
  · rw [h, zero_div, Real.zero_rpow hp.ne']
    simp
  · rw [div_self h, Real.one_rpow, mul_one]

theorem transfer {D B σ τ : V → V → ℝ} {π : V → ℝ}
    {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {C A : ℝ}
    (hf : Forward D σ π H p C) (hr : Reverse B τ π H p A)
    (hs : ∀ i j, 0 ≤ σ i j) (ht : ∀ i j, 0 ≤ τ i j)
    (hp : 0 < p) (hc : 0 ≤ C) (F : W → V → ℝ) :
    moments D σ (distP p F) p ≤ (C * A) * moments B τ (distP p F) p := by
  rw [← sum_edge D σ hs hp F, ← sum_edge B τ ht hp F]
  calc
    _ ≤ ∑ k, C * vert π p (H (F k)) := Finset.sum_le_sum fun k _ => hf (F k)
    _ = C * ∑ k, vert π p (H (F k)) := by rw [Finset.mul_sum]
    _ ≤ C * ∑ k, A * edge B τ p (F k) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hr (F k)) hc
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end Lewis.Bridge
