import Scalar.PathCore

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V : Type*} [Fintype V]

theorem pathAverage_sub (n : ℕ) (P : ℕ → V → V → ℝ)
    (F G : MarkovPath V n → ℝ) (x : V) :
    pathAverage n P (fun ω => F ω - G ω) x = pathAverage n P F x - pathAverage n P G x := by
  simp only [pathAverage, mul_sub, Finset.sum_sub_distrib]

theorem pathAverage_nonneg (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (F : MarkovPath V n → ℝ) (hF : ∀ ω, 0 ≤ F ω) (x : V) :
    0 ≤ pathAverage n P F x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pathProb_nonneg n P hP _) (hF _)

theorem pathAverage_abs_le (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (F G : MarkovPath V n → ℝ) (hFG : ∀ ω, |F ω| ≤ G ω) (x : V) :
    |pathAverage n P F x| ≤ pathAverage n P G x := by
  unfold pathAverage
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  have hp := pathProb_nonneg n P hP (Fin.cons x ξ)
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (hFG (Fin.cons x ξ)) hp

theorem pathAverage_rpow_le (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (hmass : ∀ i x, ∑ y, P i x y = 1)
    (F : MarkovPath V n → ℝ) (hF : ∀ ω, 0 ≤ F ω) {a : ℝ} (ha : 1 ≤ a) (x : V) :
    (pathAverage n P F x) ^ a ≤ pathAverage n P (fun ω => F ω ^ a) x :=
  Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ _ _
    (fun _ _ => pathProb_nonneg n P hP _) (pathAverage_mass n P hmass x) (fun _ _ => hF _) ha

private theorem pathAverage_sq_le (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (hmass : ∀ i x, ∑ y, P i x y = 1)
    (F : MarkovPath V n → ℝ) (x : V) :
    (pathAverage n P F x) ^ 2 ≤ pathAverage n P (fun ω => F ω ^ 2) x :=
  Real.pow_arith_mean_le_arith_mean_pow_of_even Finset.univ _ _
    (fun _ _ => pathProb_nonneg n P hP _) (pathAverage_mass n P hmass x) (by decide)

/-- Jensen for the square function: apply the square coordinatewise, then the real power. -/
theorem pathAverage_square_sum_le {ι : Type*} (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (hmass : ∀ i x, ∑ y, P i x y = 1)
    (S : Finset ι) (F : ι → MarkovPath V n → ℝ) {a : ℝ} (ha : 1 ≤ a) (x : V) :
    (∑ i ∈ S, (pathAverage n P (F i) x)^2) ^ a ≤
      pathAverage n P (fun ω => (∑ i ∈ S, (F i ω)^2) ^ a) x := by
  have hsum :
      (∑ i ∈ S, (pathAverage n P (F i) x)^2) ≤
        pathAverage n P (fun ω => ∑ i ∈ S, (F i ω)^2) x := by
    calc
      _ ≤ ∑ i ∈ S, pathAverage n P (fun ω => (F i ω)^2) x :=
        Finset.sum_le_sum fun i _ => pathAverage_sq_le n P hP hmass (F i) x
      _ = _ := by
        unfold pathAverage
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum ..).symm
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum
    (zero_le_one.trans ha)).trans
    (pathAverage_rpow_le n P hP hmass _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ha x)

theorem vert_pathAverage_le (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hP : ∀ i x y, 0 ≤ P i x y) (hmass : ∀ i x, ∑ y, P i x y = 1)
    (hπ : ∀ x, 0 ≤ π x) (F : MarkovPath V n → ℝ) (hF : ∀ ω, 0 ≤ F ω)
    {a : ℝ} (ha : 1 ≤ a) :
    vert π a (pathAverage n P F) ≤ vert (pathWeight n P π) a F := by
  unfold vert
  rw [← sum_pathAverage]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ x)
  rw [abs_of_nonneg (pathAverage_nonneg n P hP F hF x)]
  simp only [abs_of_nonneg (hF _)]
  exact pathAverage_rpow_le n P hP hmass F hF ha x

theorem vert_path_initial (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hmass : ∀ i x, ∑ y, P i x y = 1) (f : V → ℝ) (a : ℝ) :
    vert (pathWeight n P π) a (fun ω => f (pathState ω 0)) = vert π a f := by
  unfold vert
  rw [← sum_pathAverage]
  refine Finset.sum_congr rfl fun x _ => congrArg (fun s => π x * s) ?_
  have he : pathAverage n P (fun ω => |f (pathState ω 0)| ^ a) x =
      pathAverage n P (fun _ => |f x| ^ a) x := by
    simp only [pathAverage, pathState_zero, Fin.cons_zero]
  rw [he, pathAverage_const n P hmass]

end Lewis.Bridge
