import Mathlib

noncomputable section

open scoped BigOperators

namespace Lewis

variable {V : Type*} [Fintype V]

/-- The untruncated pointwise budget controlled by the dominating kernels. -/
def stoppingBudget (n : ℕ) (A : ℕ → V → V → ℝ) (f : ℕ → V → ℝ) (x : V) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ∑ y, A j x y * f j y

/-- Restrict each input to the vertices whose budget is at most the threshold. -/
def stoppingCutoff (n : ℕ) (A : ℕ → V → V → ℝ) (f : ℕ → V → ℝ) (c : ℝ)
    (j : ℕ) (y : V) : ℝ := by
  classical
  exact if stoppingBudget n A f y ≤ c then f j y else 0

private theorem kernel_sum (s : Finset ℕ) (M : ℕ → V → ℝ) (p : V → ℝ)
    (Q : ℕ → V → V → ℝ) (f : ℕ → V → ℝ)
    (h : ∀ j ∈ s, ∀ y, M j y = ∑ z, p z * Q j z y) :
    (∑ j ∈ s, ∑ y, M j y * f j y) =
      ∑ z, p z * (∑ j ∈ s, ∑ y, Q j z y * f j y) := by
  calc
    _ = ∑ j ∈ s, ∑ y, ∑ z, p z * (Q j z y * f j y) := by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun y _ => ?_
      rw [h j hj y, Finset.sum_mul]
      simp only [mul_assoc]
    _ = ∑ j ∈ s, ∑ z, p z * ∑ y, Q j z y * f j y := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Backward induction for the pointwise truncation bound on a finite grid. -/
theorem stopping_bound (n : ℕ) (P : ℕ → ℕ → V → V → ℝ)
    (K A : ℕ → V → V → ℝ) (f : ℕ → V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hP : ∀ i j, i ≤ j → ∀ x y, 0 ≤ P i j x y)
    (hPmass : ∀ i j, i ≤ j → ∀ x, ∑ y, P i j x y = 1)
    (hdiag : ∀ i x y, P i i x y = (by classical exact if x = y then (1 : ℝ) else 0))
    (hcomp : ∀ i j k, i ≤ j → j ≤ k → ∀ x y,
      P i k x y = ∑ z, P i j x z * P j k z y)
    (hK : ∀ j x y, 0 ≤ K j x y) (hKmass : ∀ j x, ∑ y, K j x y = 1)
    (hKcomp : ∀ j x y, K j x y = ∑ z, K 0 x z * P 0 j z y)
    (hA : ∀ j x y, 0 ≤ A j x y) (hdom : ∀ i j, i ≤ j → ∀ x y, P i j x y ≤ A j x y)
    (hf : ∀ j y, 0 ≤ f j y) (x : V) :
    (∑ j ∈ Finset.range (n + 1), ∑ y, K j x y * stoppingCutoff n A f c j y) ≤ c := by
  classical
  let f₀ := stoppingCutoff n A f c
  let tail (i : ℕ) (x : V) := ∑ j ∈ Finset.Ico i (n + 1), ∑ y, P i j x y * f₀ j y
  have hcut (j : ℕ) (y : V) : 0 ≤ f₀ j y ∧ f₀ j y ≤ f j y := by
    unfold f₀ stoppingCutoff
    split_ifs
    · exact ⟨hf j y, le_rfl⟩
    · exact ⟨le_rfl, hf j y⟩
  have hgood (i : ℕ) (x : V) (hx : stoppingBudget n A f x ≤ c) : tail i x ≤ c := by
    calc
      tail i x ≤ ∑ j ∈ Finset.Ico i (n + 1), ∑ y, A j x y * f j y := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul (hdom i j (Finset.mem_Ico.mp hj).1 x y) (hcut j y).2
          (hcut j y).1 (hA j x y)
      _ ≤ stoppingBudget n A f x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j _ _
          exact Finset.sum_nonneg fun y _ => mul_nonneg (hA j x y) (hf j y)
      _ ≤ c := hx
  have havg {p v : V → ℝ} (hp : ∀ y, 0 ≤ p y) (hmass : ∑ y, p y = 1)
      (hv : ∀ y, v y ≤ c) : (∑ y, p y * v y) ≤ c := by
    calc
      _ ≤ ∑ y, p y * c := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv y) (hp y)
      _ = c := by rw [← Finset.sum_mul, hmass, one_mul]
  have htail (i : ℕ) (hi : i ≤ n + 1) : ∀ x, tail i x ≤ c := by
    refine Nat.decreasingInduction (motive := fun k _ => ∀ x, tail k x ≤ c) ?_ ?_ hi
    · intro k hk ih x
      by_cases hx : stoppingBudget n A f x ≤ c
      · exact hgood k x hx
      · have hzero : f₀ k x = 0 := by simp only [f₀, stoppingCutoff, if_neg hx]
        calc
          tail k x = f₀ k x + ∑ j ∈ Finset.Ico (k + 1) (n + 1), ∑ y, P k j x y * f₀ j y := by
            unfold tail
            rw [Finset.sum_eq_sum_Ico_succ_bot hk]
            simp only [hdiag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          _ = ∑ y, P k (k + 1) x y * tail (k + 1) y := by
            rw [hzero, zero_add]
            apply kernel_sum
            intro j hj y
            exact hcomp k (k + 1) j (Nat.le_succ k) (Finset.mem_Ico.mp hj).1 x y
          _ ≤ c := havg (hP k (k + 1) (Nat.le_succ k) x)
            (hPmass k (k + 1) (Nat.le_succ k) x) ih
    · intro x
      simpa only [tail, Finset.Ico_self, Finset.sum_empty] using hc
  calc
    (∑ j ∈ Finset.range (n + 1), ∑ y, K j x y * stoppingCutoff n A f c j y)
        = ∑ y, K 0 x y * tail 0 y := by
          have h := kernel_sum (Finset.range (n + 1)) (fun j => K j x) (K 0 x)
            (P 0) f₀ (fun j _ y => hKcomp j x y)
          simpa only [tail, Nat.Ico_zero_eq_range, f₀] using h
    _ ≤ c := havg (hK 0 x) (hKmass 0 x) (htail 0 (Nat.zero_le _))

end Lewis
