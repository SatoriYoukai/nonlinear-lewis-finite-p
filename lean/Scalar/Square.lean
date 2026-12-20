import Scalar.SquareStep

/-! Reverse martingale square function, finite weighted form.
No normalization of the weights is required. -/

noncomputable section

namespace Lewis.Bridge

variable {Ω : Type*}

namespace SqStep

/-- Sum of squared differences already encountered when reading Z backwards. -/
def variation (Z : ℕ → Ω → ℝ) (n i : ℕ) (x : Ω) : ℝ :=
  ∑ k ∈ Finset.Ico i n, (Z k x - Z (k + 1) x) ^ 2

theorem variation_nonneg (Z : ℕ → Ω → ℝ) (n i : ℕ) (x : Ω) :
    0 ≤ variation Z n i x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem variation_step (Z : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (x : Ω) :
    variation Z n i x = variation Z n (i + 1) x + (Z i x - Z (i + 1) x) ^ 2 := by
  unfold variation
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, add_comm]

private theorem future (Z : ℕ → Ω → ℝ) {n i : ℕ} {x y : Ω}
    (he : ∀ j, i < j → j ≤ n → Z j x = Z j y) :
    variation Z n (i + 1) x = variation Z n (i + 1) y := by
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
  rw [he k (by omega) (by omega), he (k + 1) (by omega) (by omega)]

variable [Fintype Ω]

private theorem expected_step {a : ℝ} (ha : 1 < a) (n : ℕ) (w : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (i : ℕ) (hi : i < n)
    (hm : ∀ g : Ω → ℝ, (∀ x y, (∀ j, i < j → j ≤ n → Z j x = Z j y) → g x = g y) →
      ∑ ω, w ω * (Z i ω - Z (i + 1) ω) * g ω = 0) :
    (∑ ω, w ω * potential a (variation Z n i ω) (Z i ω)) ≤
      ∑ ω, w ω * potential a (variation Z n (i + 1) ω) (Z (i + 1) ω) := by
  let g := fun ω => coefficient a (variation Z n (i + 1) ω) (Z (i + 1) ω)
  have hz : ∑ ω, w ω * (Z i ω - Z (i + 1) ω) * g ω = 0 := by
    refine hm g ?_
    intro x y he
    unfold g
    rw [future Z he, he (i + 1) (Nat.lt_succ_self _) hi]
  calc
    _ ≤ ∑ ω, (w ω * potential a (variation Z n (i + 1) ω) (Z (i + 1) ω) +
        w ω * (Z i ω - Z (i + 1) ω) * g ω) := by
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [variation_step Z hi, mul_assoc (w ω) (Z i ω - Z (i + 1) ω), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (step ha (variation_nonneg Z n (i + 1) ω) (Z (i + 1) ω) (Z i ω)) (hw ω)
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

end SqStep

open SqStep

/-- In the reverse filtration the increment at i annihilates every function
of the future values with indices i+1 through n. -/
theorem martingale_square [Fintype Ω] {r : ℝ} (hr : 2 < r)
    (n : ℕ) (w : Ω → ℝ) (Z : ℕ → Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hm : ∀ i < n, ∀ g : Ω → ℝ,
      (∀ x y, (∀ j, i < j → j ≤ n → Z j x = Z j y) → g x = g y) →
      ∑ ω, w ω * (Z i ω - Z (i + 1) ω) * g ω = 0) :
    (∑ ω, w ω * (∑ i ∈ Finset.range n, (Z i ω - Z (i + 1) ω) ^ 2) ^ (r / 2)) ≤
      squareConst r * ∑ ω, w ω * |Z 0 ω| ^ r := by
  have ha : 1 < r / 2 := by linarith
  let F := fun i => ∑ ω, w ω * potential (r / 2) (variation Z n i ω) (Z i ω)
  have hmono (i : ℕ) (hi : i ≤ n) : F 0 ≤ F i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (ih (Nat.le_of_succ_le hi)).trans
        (SqStep.expected_step ha n w Z hw i hi (hm i hi))
  have hinit : F n ≤ 0 := by
    refine Finset.sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hw ω) ?_
    rw [show variation Z n n ω = 0 by simp [variation]]
    exact initial ha _
  have hF := (hmono n le_rfl).trans hinit
  calc
    _ ≤ 2 * F 0 + squareConst r * (∑ ω, w ω * |Z 0 ω| ^ r) := by
      unfold F
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← Nat.Ico_zero_eq_range]
      change w ω * (variation Z n 0 ω) ^ (r / 2) ≤ _
      linarith only [mul_le_mul_of_nonneg_left
        (SqStep.final_bound hr (variation_nonneg Z n 0 ω) (Z 0 ω)) (hw ω)]
    _ ≤ _ := by linarith only [hF]

end Lewis.Bridge

