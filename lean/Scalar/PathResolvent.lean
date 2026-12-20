import Scalar.PathMoment
import Scalar.Basic

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V : Type*} [Fintype V]
variable {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

/-- Prepend the initial time zero to the positive-time grid. -/
def rotaTime (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => t k

/-- The unsquared resolvent transitions on the grid. -/
def rotaStep (R : ℝ → V → V → ℝ) (t : ℕ → ℝ) (k : ℕ) : V → V → ℝ :=
  U R (rotaTime t k) (t k)

private theorem rotaTime_nonneg (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (k : ℕ) :
    0 ≤ rotaTime t k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (ht k).le

private theorem rotaTime_le (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Monotone t) (k : ℕ) :
    rotaTime t k ≤ t k := by
  cases k with
  | zero => exact (ht 0).le
  | succ k => exact hm (Nat.le_succ k)

theorem rotaStep_nonneg (h : Flow B π R K) (t : ℕ → ℝ)
    (ht : ∀ i, 0 < t i) (hm : Monotone t) (k : ℕ) (x y : V) :
    0 ≤ rotaStep R t k x y :=
  U_nonneg h (rotaTime_nonneg t ht k) (rotaTime_le t ht hm k) (ht k) x y

theorem rotaStep_mass (h : Flow B π R K) (t : ℕ → ℝ)
    (ht : ∀ i, 0 < t i) (hm : Monotone t) (k : ℕ) (x : V) :
    ∑ y, rotaStep R t k x y = 1 :=
  U_mass h (rotaTime_nonneg t ht k) (rotaTime_le t ht hm k) (ht k) x

theorem rotaStep_balance (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Monotone t)
    (k : ℕ) (x y : V) :
    π x * rotaStep R t k x y = π y * rotaStep R t k y x :=
  U_balance h hs hπ (rotaTime_nonneg t ht k) (rotaTime_le t ht hm k) (ht k) x y

private theorem rowMap_comp {P Q S : V → V → ℝ}
    (hP : ∀ i j, P i j = ∑ z, Q i z * S z j) (f : V → ℝ) :
    rowMap P f = rowMap Q (rowMap S f) := by
  funext i
  unfold rowMap
  simp_rw [hP, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm

private theorem rowMap_zeroR (h : Flow B π R K) (f : V → ℝ) : rowMap (R 0) f = f := by
  classical
  funext i
  simp only [rowMap, zeroR h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

private theorem balanceR_nonnegTime (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {s : ℝ} (ht : 0 ≤ s) (i j : V) :
    π i * R s i j = π j * R s j i := by
  classical
  rcases ht.eq_or_lt with he | hp
  · subst s
    by_cases hij : i = j
    · subst j; rfl
    · simp only [zeroR h, if_neg hij, if_neg (Ne.symm hij), mul_zero]
  · exact balanceR h hs hπ hp i j

private theorem rotaStep_reverse (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Monotone t)
    (k : ℕ) (i j : V) :
    R (t k) i j = ∑ z, rotaStep R t k i z * R (rotaTime t k) z j := by
  apply mul_left_cancel₀ (hπ i).ne'
  have h0 := rotaTime_nonneg t ht k
  have hle := rotaTime_le t ht hm k
  calc
    _ = π j * R (t k) j i := balanceR h hs hπ (ht k) i j
    _ = ∑ z, π j * (R (rotaTime t k) j z * rotaStep R t k z i) := by
      rw [U_transition h h0 hle (ht k) j i, Finset.mul_sum]
      rfl
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      calc
        _ = (π j * R (rotaTime t k) j z) * rotaStep R t k z i := by ring
        _ = (π z * rotaStep R t k z i) * R (rotaTime t k) z j := by
          rw [balanceR_nonnegTime h hs hπ h0 j z]
          ring
        _ = _ := by
          rw [rotaStep_balance h hs hπ t ht hm k z i]
          ring

theorem rota_forward (h : Flow B π R K) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hm : Monotone t) (k : ℕ) (f : V → ℝ) :
    pathForward k (rotaStep R t) f = rowMap (R (rotaTime t k)) f := by
  induction k generalizing f with
  | zero => exact (rowMap_zeroR h f).symm
  | succ k ih =>
    rw [pathForward_last, ih]
    exact (rowMap_comp (U_transition h (rotaTime_nonneg t ht k) (rotaTime_le t ht hm k)
      (ht k)) f).symm

theorem rota_backward (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Monotone t)
    (k : ℕ) (f : V → ℝ) :
    pathBackward k (rotaStep R t) f = rowMap (R (rotaTime t k)) f := by
  induction k with
  | zero => exact (rowMap_zeroR h f).symm
  | succ k ih =>
    rw [pathBackward_last, ih]
    exact (rowMap_comp (rotaStep_reverse h hs hπ t ht hm k) f).symm

/-- Reverse martingale along the unsquared resolvent path. -/
def rotaProcess (R : ℝ → V → V → ℝ) (t : ℕ → ℝ) (f : V → ℝ) (n k : ℕ)
    (ω : MarkovPath V n) : ℝ :=
  rowMap (R (rotaTime t k)) f (pathState ω k)

theorem rotaProcess_zero (h : Flow B π R K) (t : ℕ → ℝ) (f : V → ℝ) (n : ℕ)
    (ω : MarkovPath V n) : rotaProcess R t f n 0 ω = f (pathState ω 0) := by
  simp only [rotaProcess, rotaTime, rowMap_zeroR h]

theorem rota_average (h : Flow B π R K) (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (hm : Monotone t) (n j : ℕ) (hj : j < n) (f : V → ℝ) (x : V) :
    pathAverage n (rotaStep R t) (rotaProcess R t f n (j + 1)) x = rowMap (K (t j)) f x := by
  change pathAverage n (rotaStep R t) (fun ω => rowMap (R (t j)) f (pathState ω (j + 1))) x = _
  rw [pathAverage_state n (j + 1) hj (rotaStep R t) (rotaStep_mass h t ht hm),
    rota_forward h t ht hm]
  exact congrFun (rowMap_comp (h.square (t j) (ht j).le) f).symm x

/-- Conditional identity for all tests determined by the future of the process. -/
theorem rota_moment (h : Flow B π R K) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hm : Monotone t)
    (n k : ℕ) (hk : k ≤ n) (f : V → ℝ) (F : MarkovPath V n → ℝ)
    (hF : ∀ ω ω', (∀ j, k ≤ j → j ≤ n → rotaProcess R t f n j ω = rotaProcess R t f n j ω') →
      F ω = F ω') :
    (∑ ω, pathWeight n (rotaStep R t) π ω * f (pathState ω 0) * F ω) =
      ∑ ω, pathWeight n (rotaStep R t) π ω * rotaProcess R t f n k ω * F ω := by
  have htest (ω ω' : MarkovPath V n)
      (he : ∀ j, k ≤ j → j ≤ n → pathState ω j = pathState ω' j) : F ω = F ω' := by
    refine hF ω ω' fun j hj hj' => ?_
    rw [rotaProcess, rotaProcess, he j hj hj']
  simpa only [rota_backward h hs hπ t ht hm, rotaProcess] using
    path_moment n k hk (rotaStep R t) π (rotaStep_balance h hs hπ t ht hm)
      (rotaStep_mass h t ht hm) f F htest

end Lewis.Bridge
