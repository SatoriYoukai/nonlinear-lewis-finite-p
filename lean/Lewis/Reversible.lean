import Lewis.ObstacleKKT
import Lewis.Entropy

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]
variable {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

/-- Apply a kernel to a vertex function. -/
def rowMap (P : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j, P i j * f j

private theorem green_obs (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (a b : V → ℝ) :
    2 * obsPair π a (lap B π b) = ∑ i, ∑ j, B i j * (a i - a j) * (b i - b j) := by
  calc
    _ = 2 * (∑ i, π i * (lap B π b i * a i)) := by
      congr 1
      unfold obsPair
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ j, B i j * (b i - b j) * (a i - a j) := green_identity hs hπ b a
    _ = _ := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem obsLap_symm (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (a b : V → ℝ) : obsPair π a (lap B π b) = obsPair π b (lap B π a) := by
  apply (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0))
  rw [green_obs hs hπ a b, green_obs hs hπ b a]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem detailed_balance (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 < t) (i j : V) :
    π i * R t i j = π j * R t j i := by
  classical
  let col (z : V) : V → ℝ := fun y => R t y z
  have hcol (a : V → ℝ) (z : V) :
      obsPair π a (col z) + t * obsPair π a (lap B π (col z)) = π z * a z := by
    unfold obsPair
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ y, π y * a y * (col z y + t * lap B π (col z) y) := by
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
        simp only [col, h.inverse t ht.le, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
  have hpair : obsPair π (col j) (col i) = obsPair π (col i) (col j) := by
    unfold obsPair
    exact Finset.sum_congr rfl fun y _ => by ring
  calc
    π i * R t i j = obsPair π (col j) (col i) + t * obsPair π (col j) (lap B π (col i)) :=
      (hcol (col j) i).symm
    _ = obsPair π (col i) (col j) + t * obsPair π (col i) (lap B π (col j)) := by
      rw [hpair, obsLap_symm hs hπ (col j) (col i)]
    _ = π j * R t j i := hcol (col i) j

private theorem sub_rowMap_eq_lap {P : V → V → ℝ} (hmass : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 < π i) (b : V → ℝ) :
    b - rowMap P b = lap (fun i j => π i * P i j) π b := by
  funext i
  change b i - (∑ j, P i j * b j) = (π i)⁻¹ * ∑ j, π i * P i j * (b i - b j)
  calc
    _ = (∑ j, P i j * b i) - ∑ j, P i j * b j := by
      rw [← Finset.sum_mul, hmass, one_mul]
    _ = ∑ j, P i j * (b i - b j) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc (π i), ← mul_assoc (π i)⁻¹, inv_mul_cancel₀ (hπ i).ne', one_mul]

theorem diff_symm (h : Flow B π R K) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (a b : V → ℝ) {t : ℝ} (ht : 0 < t) :
    obsPair π a (b - rowMap (R t) b) = obsPair π b (a - rowMap (R t) a) := by
  rw [sub_rowMap_eq_lap (h.massR t ht.le) hπ b, sub_rowMap_eq_lap (h.massR t ht.le) hπ a]
  exact obsLap_symm (detailed_balance h hs hπ ht) hπ a b

theorem diff_ordered (h : Flow B π R K) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (a b : V → ℝ) (hab : ∀ i j, 0 ≤ (a i - a j) * (b i - b j)) {t : ℝ}
    (ht : 0 < t) : 0 ≤ obsPair π a (b - rowMap (R t) b) := by
  rw [sub_rowMap_eq_lap (h.massR t ht.le) hπ b]
  have hgreen := green_obs (detailed_balance h hs hπ ht) hπ a b
  have hsum : 0 ≤ ∑ i, ∑ j, (π i * R t i j) * (a i - a j) * (b i - b j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg (hπ i).le (h.posR t ht i j).le) (hab i j)
  linarith only [hgreen, hsum]

end Lewis
