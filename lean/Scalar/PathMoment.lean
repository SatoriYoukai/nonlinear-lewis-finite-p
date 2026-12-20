import Scalar.PathCore

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem pathState_tail {n : ℕ} (ω : MarkovPath V (n + 1)) (k : ℕ) :
    pathState (Fin.tail ω) k = pathState ω (k + 1) := by
  calc
    _ = pathState (n := n + 1) (Fin.cons (ω 0) (Fin.tail ω)) (k + 1) :=
      (pathState_cons_succ (ω 0) (Fin.tail ω) k).symm
    _ = _ := by rw [Fin.cons_self_tail]

private theorem path_strip (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hbal : ∀ i x y, π x * P i x y = π y * P i y x)
    (f : V → ℝ) (F : MarkovPath V n → ℝ) :
    (∑ ω : MarkovPath V (n + 1), pathWeight (n + 1) P π ω *
      f (pathState ω 0) * F (Fin.tail ω)) =
      ∑ ξ : MarkovPath V n, pathWeight n (pathShift P) π ξ * rowMap (P 0) f (pathState ξ 0) *
        F ξ := by
  rw [sum_path_cons]
  simp only [pathWeight, pathProb_cons, pathState_zero, Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold rowMap
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (pathProb n (pathShift P) ξ * f x * F ξ) * hbal 0 x (ξ 0)

private theorem path_strip_tail (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hbal : ∀ i x y, π x * P i x y = π y * P i y x)
    (hmass : ∀ i x, ∑ y, P i x y = 1) (F : MarkovPath V n → ℝ) :
    (∑ ω : MarkovPath V (n + 1), pathWeight (n + 1) P π ω * F (Fin.tail ω)) =
      ∑ ω : MarkovPath V n, pathWeight n (pathShift P) π ω * F ω := by
  have he (y : V) : rowMap (P 0) (fun _ => 1) y = 1 := by
    simpa only [rowMap, mul_one] using hmass 0 y
  simpa only [mul_one, he] using path_strip n P π hbal (fun _ => 1) F

/-- Conditional mean of the initial function given the path from time `k` onward. -/
theorem path_moment (n k : ℕ) (hk : k ≤ n) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hbal : ∀ i x y, π x * P i x y = π y * P i y x)
    (hmass : ∀ i x, ∑ y, P i x y = 1)
    (f : V → ℝ) (F : MarkovPath V n → ℝ)
    (hF : ∀ ω ω', (∀ j, k ≤ j → j ≤ n → pathState ω j = pathState ω' j) → F ω = F ω') :
    (∑ ω, pathWeight n P π ω * f (pathState ω 0) * F ω) =
      ∑ ω, pathWeight n P π ω * pathBackward k P f (pathState ω k) * F ω := by
  induction n generalizing k P f with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      let G (ξ : MarkovPath V n) := F (Fin.cons (ξ 0) ξ)
      have hFG (ω : MarkovPath V (n + 1)) : F ω = G (Fin.tail ω) := by
        apply hF
        intro j hj hlast
        have hj' : j - 1 + 1 = j := by omega
        rw [← hj', ← pathState_tail ω, pathState_cons_succ]
      have hG (ξ ζ : MarkovPath V n)
          (hξζ : ∀ j, k ≤ j → j ≤ n → pathState ξ j = pathState ζ j) : G ξ = G ζ := by
        apply hF
        intro j hj hlast
        have hj' : j - 1 + 1 = j := by omega
        rw [← hj', pathState_cons_succ, pathState_cons_succ]
        exact hξζ (j - 1) (by omega) (by omega)
      let P' := pathShift P
      let m := pathBackward k P' (rowMap (P 0) f)
      calc
        _ = ∑ ω, pathWeight (n + 1) P π ω * f (pathState ω 0) * G (Fin.tail ω) := by
          exact Finset.sum_congr rfl fun ω _ => by rw [hFG]
        _ = ∑ ξ, pathWeight n P' π ξ * rowMap (P 0) f (pathState ξ 0) * G ξ :=
          path_strip n P π hbal f G
        _ = ∑ ξ, pathWeight n P' π ξ * m (pathState ξ k) * G ξ :=
          ih k (Nat.le_of_succ_le_succ hk) P' (fun i => hbal (i + 1))
            (fun i => hmass (i + 1)) (rowMap (P 0) f) G hG
        _ = ∑ ω, pathWeight (n + 1) P π ω *
            m (pathState (Fin.tail ω) k) * G (Fin.tail ω) := by
          simpa only [mul_assoc] using (path_strip_tail n P π hbal hmass
            (fun ξ => m (pathState ξ k) * G ξ)).symm
        _ = _ := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [pathState_tail ω, ← hFG ω]
          rfl

end Lewis.Bridge
