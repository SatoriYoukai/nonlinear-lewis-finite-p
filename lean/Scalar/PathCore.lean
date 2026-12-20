import Bridge.Defs

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V : Type*} [Fintype V]

/-- A list of states with `n` transitions. -/
abbrev MarkovPath (V : Type*) (n : ℕ) := Fin (n + 1) → V

/-- Read a state at a natural index, held constant after the final state. -/
def pathState {n : ℕ} (ω : MarkovPath V n) (k : ℕ) : V :=
  ω ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

omit [Fintype V] in
@[simp] theorem pathState_zero {n : ℕ} (ω : MarkovPath V n) : pathState ω 0 = ω 0 := by
  unfold pathState
  congr 1

omit [Fintype V] in
@[simp] theorem pathState_cons_succ {n : ℕ} (x : V) (ω : MarkovPath V n) (k : ℕ) :
    pathState (n := n + 1) (Fin.cons x ω) (k + 1) = pathState ω k := by
  unfold pathState
  have he :
      (⟨min (k + 1) (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 2)) =
        (⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)).succ := by
    ext
    change min (k + 1) (n + 1) = min k n + 1
    omega
  rw [he, Fin.cons_succ]

theorem sum_path_cons {n : ℕ} (F : (Fin (n + 1) → V) → ℝ) :
    (∑ ω, F ω) = ∑ x : V, ∑ ξ : Fin n → V, F (Fin.cons x ξ) := by
  have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => V))
    (fun z => F (Fin.cons z.1 z.2)) F (fun _ => rfl)
  rw [Fintype.sum_prod_type] at he
  exact he.symm

/-- Remove the first transition from an indexed family. -/
def pathShift (P : ℕ → V → V → ℝ) : ℕ → V → V → ℝ := fun i => P (i + 1)

/-- Conditional path weight given the path's initial state. -/
def pathProb : (n : ℕ) → (ℕ → V → V → ℝ) → MarkovPath V n → ℝ
  | 0, _, _ => 1
  | n + 1, P, ω => P 0 (pathState ω 0) (pathState ω 1) * pathProb n (pathShift P) (Fin.tail ω)

omit [Fintype V] in
theorem pathProb_cons {n : ℕ} (P : ℕ → V → V → ℝ) (x : V) (ω : MarkovPath V n) :
    pathProb (n + 1) P (Fin.cons x ω) =
      P 0 x (pathState ω 0) * pathProb n (pathShift P) ω := by
  rw [pathProb]
  have hc := pathState_cons_succ x ω 0
  change pathState (n := n + 1) (Fin.cons x ω) 1 = pathState ω 0 at hc
  rw [hc]
  simp only [pathState_zero, Fin.cons_zero, Fin.tail_cons]

omit [Fintype V] in
theorem pathProb_nonneg (n : ℕ) (P : ℕ → V → V → ℝ)
    (hP : ∀ k x y, 0 ≤ P k x y) (ω : MarkovPath V n) : 0 ≤ pathProb n P ω := by
  induction n generalizing P with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [pathProb]
    exact mul_nonneg (hP 0 _ _) (ih (pathShift P) (fun k => hP (k + 1)) _)

/-- Path weight with an initial distribution, which need not be normalised. -/
def pathWeight (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ) (ω : MarkovPath V n) : ℝ :=
  π (pathState ω 0) * pathProb n P ω

omit [Fintype V] in
theorem pathWeight_nonneg (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ)
    (hP : ∀ k x y, 0 ≤ P k x y) (hπ : ∀ x, 0 ≤ π x) (ω : MarkovPath V n) :
    0 ≤ pathWeight n P π ω :=
  mul_nonneg (hπ _) (pathProb_nonneg n P hP ω)

/-- Take a weighted mean over paths with prescribed initial state. -/
def pathAverage (n : ℕ) (P : ℕ → V → V → ℝ) (F : MarkovPath V n → ℝ) (x : V) : ℝ :=
  ∑ ξ : Fin n → V, pathProb n P (Fin.cons x ξ) * F (Fin.cons x ξ)

theorem pathAverage_cons (n : ℕ) (P : ℕ → V → V → ℝ) (F : MarkovPath V (n + 1) → ℝ)
    (x : V) :
    pathAverage (n + 1) P F x =
      rowMap (P 0) (fun y => pathAverage n (pathShift P) (fun ω => F (Fin.cons x ω)) y) x := by
  unfold pathAverage
  rw [sum_path_cons]
  unfold rowMap
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [pathProb_cons]
  simp only [pathState_zero, Fin.cons_zero, mul_assoc]

theorem pathAverage_const (n : ℕ) (P : ℕ → V → V → ℝ)
    (hmass : ∀ k x, ∑ y, P k x y = 1) (c : ℝ) (x : V) :
    pathAverage n P (fun _ => c) x = c := by
  induction n generalizing P x with
  | zero => simp [pathAverage, pathProb]
  | succ n ih =>
    rw [pathAverage_cons]
    unfold rowMap
    have hsub (y : V) : pathAverage n (pathShift P) (fun _ => c) y = c := by
      exact ih (pathShift P) (fun k => hmass (k + 1)) y
    simp only [hsub, ← Finset.sum_mul, hmass, one_mul]

theorem pathAverage_mass (n : ℕ) (P : ℕ → V → V → ℝ)
    (hmass : ∀ k x, ∑ y, P k x y = 1) (x : V) :
    (∑ ξ : Fin n → V, pathProb n P (Fin.cons x ξ)) = 1 := by
  simpa only [pathAverage, mul_one] using pathAverage_const n P hmass 1 x

theorem sum_pathAverage (n : ℕ) (P : ℕ → V → V → ℝ) (π : V → ℝ) (F : MarkovPath V n → ℝ) :
    (∑ x, π x * pathAverage n P F x) = ∑ ω, pathWeight n P π ω * F ω := by
  rw [sum_path_cons]
  unfold pathAverage pathWeight
  simp only [pathState_zero, Fin.cons_zero, Finset.mul_sum, mul_assoc]

/-- Act on a function at step `k` and return its mean at step zero. -/
def pathForward : ℕ → (ℕ → V → V → ℝ) → (V → ℝ) → (V → ℝ)
  | 0, _, f => f
  | k + 1, P, f => rowMap (P 0) (pathForward k (pathShift P) f)

theorem pathForward_last (k : ℕ) (P : ℕ → V → V → ℝ) (f : V → ℝ) :
    pathForward (k + 1) P f = pathForward k P (rowMap (P k) f) := by
  induction k generalizing P f with
  | zero => rfl
  | succ k ih =>
    exact congrArg (rowMap (P 0)) (ih (pathShift P) f)

/-- Act on a function at step zero and return its mean at step `k` under reversed transitions. -/
def pathBackward : ℕ → (ℕ → V → V → ℝ) → (V → ℝ) → (V → ℝ)
  | 0, _, f => f
  | k + 1, P, f => pathBackward k (pathShift P) (rowMap (P 0) f)

theorem pathBackward_last (k : ℕ) (P : ℕ → V → V → ℝ) (f : V → ℝ) :
    pathBackward (k + 1) P f = rowMap (P k) (pathBackward k P f) := by
  induction k generalizing P f with
  | zero => rfl
  | succ k ih => exact ih (pathShift P) (rowMap (P 0) f)

theorem pathAverage_state (n k : ℕ) (hk : k ≤ n) (P : ℕ → V → V → ℝ)
    (hmass : ∀ i x, ∑ y, P i x y = 1) (f : V → ℝ) (x : V) :
    pathAverage n P (fun ω => f (pathState ω k)) x = pathForward k P f x := by
  induction n generalizing k P x with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp [pathAverage, pathState_zero, pathProb, pathForward]
  | succ n ih =>
    cases k with
    | zero =>
      change (∑ ξ : Fin (n + 1) → V, pathProb (n + 1) P (Fin.cons x ξ) *
        f (pathState (n := n + 1) (Fin.cons x ξ) 0)) = f x
      simp only [pathState_zero, Fin.cons_zero, ← Finset.sum_mul, pathAverage_mass _ _ hmass, one_mul]
    | succ k =>
      rw [pathAverage_cons]
      simp only [pathState_cons_succ, pathForward]
      exact congrArg (fun u => rowMap (P 0) u x) (funext fun y =>
        ih k (Nat.le_of_succ_le_succ hk) (pathShift P) (fun i => hmass (i + 1)) y)

end Lewis.Bridge
