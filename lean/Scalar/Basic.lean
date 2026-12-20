import Bridge.Geometry

/-! Reversibility, propagation and the eigenvalues of squared resolvents. -/

noncomputable section
open scoped Matrix
namespace Lewis.Bridge
open Resolvent

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ}

theorem balanceR (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 < t) (i j : V) :
    π i * R t i j = π j * R t j i := by
  classical
  by_cases hij : i = j
  · subst j; rfl
  let v (x y : V) : ℝ := if y = x then 1 else 0
  have hh := diff_symm h hs hπ (v i) (v j) ht
  simp only [obsPair, Pi.sub_apply, rowMap, v, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, hij, Ne.symm hij, ↓reduceIte] at hh
  linarith only [hh]

theorem balanceK (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 < t) (i j : V) :
    π i * K t i j = π j * K t j i := by
  rw [h.square t ht.le, h.square t ht.le, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, balanceR h hs hπ ht i k, balanceR h hs hπ ht j k]
  ring

theorem zeroR (h : Flow B π R K) (i j : V) :
    R 0 i j = (by classical exact if i = j then (1 : ℝ) else 0) := by
  simpa only [zero_mul, add_zero] using h.inverse 0 le_rfl i j

def U (R : ℝ → V → V → ℝ) (s t : ℝ) (i j : V) : ℝ :=
  (s / t) * (by classical exact if i = j then (1 : ℝ) else 0) + (1 - s/t) * R t i j

theorem U_nonneg (h : Flow B π R K) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) (i j : V) : 0 ≤ U R s t i j := by
  unfold U
  apply add_nonneg (mul_nonneg (div_nonneg hs ht.le) (by split <;> norm_num))
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (h.posR t ht i j).le

theorem U_mass (h : Flow B π R K) {s t : ℝ} (_hs : 0 ≤ s) (_hst : s ≤ t)
    (ht : 0 < t) (i : V) : ∑ j, U R s t i j = 1 := by
  classical
  simp only [U, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, h.massR t ht.le, mul_one]
  ring

theorem U_balance (h : Flow B π R K) (hb : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {s t : ℝ} (_hs : 0 ≤ s) (_hst : s ≤ t)
    (ht : 0 < t) (i j : V) : π i * U R s t i j = π j * U R s t j i := by
  by_cases hij : i = j
  · subst j; rfl
  simp only [U, if_neg hij, if_neg (Ne.symm hij), mul_zero, zero_add]
  linear_combination (1 - s/t) * balanceR h hb hπ ht i j

private theorem left_inverse [DecidableEq V] (h : Flow B π R K) {t : ℝ} (ht : 0 ≤ t) :
    A B π t * Matrix.of (R t) = 1 := by
  ext i j
  rw [A_col, Matrix.one_apply]
  by_cases hij : i = j <;>
    simpa only [Matrix.of_apply, hij, ↓reduceIte] using h.inverse t ht i j

theorem U_transition (h : Flow B π R K) {s t : ℝ} (hs : 0 ≤ s) (_hst : s ≤ t)
    (ht : 0 < t) (i j : V) : R t i j = ∑ z, R s i z * U R s t z j := by
  classical
  have ha : A B π s = (s / t) • A B π t + (1 - s / t) • (1 : Matrix V V ℝ) := by
    rw [A, A, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', add_right_comm, ← add_smul,
      show s / t + (1 - s / t) = 1 by ring, one_smul]
  have hu : A B π s * Matrix.of (R t) = Matrix.of (U R s t) := by
    rw [ha, add_mul, Matrix.smul_mul, Matrix.smul_mul, left_inverse h ht.le, one_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.of_apply, U]
  have he : Matrix.of (R t) = Matrix.of (R s) * Matrix.of (U R s t) := by
    rw [← hu, ← mul_assoc, mul_eq_one_comm.mp (left_inverse h hs), one_mul]
  exact congrArg (fun M : Matrix V V ℝ => M i j) he

theorem eigenK (h : Flow B π R K) (v : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ i, lap B π v i = a * v i) (s : ℝ) (hs : 0 < s) :
    action (K s) v = ((1 + s * a)^2)⁻¹ • v := by
  classical
  have hv : A B π s *ᵥ v = (1 + s * a) • v := by
    funext i
    rw [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Resolvent.L_apply, he]
    ring
  have hx : (1 + s * a) • (Matrix.of (R s) *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp (left_inverse h hs.le), Matrix.one_mulVec]
  have hy : Matrix.of (R s) *ᵥ v = (1 + s * a)⁻¹ • v := by
    have hh := congrArg (fun w : V → ℝ => (1 + s * a)⁻¹ • w) hx
    simpa only [inv_smul_smul₀ (by positivity : 1 + s * a ≠ 0)] using hh
  have hz : Matrix.of (K s) = Matrix.of (R s) * Matrix.of (R s) := by
    ext i j
    exact h.square s hs.le i j
  change Matrix.of (K s) *ᵥ v = _
  rw [hz, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul, hy, smul_smul, sq, mul_inv]

end Lewis.Bridge
