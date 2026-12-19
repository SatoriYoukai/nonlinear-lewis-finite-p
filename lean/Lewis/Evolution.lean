import Lewis.Transitions
import Lewis.Resolvent

/-! Markov transitions from an earlier squared resolvent to a later one. -/

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]

namespace Evolution

open Resolvent

variable {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}
variable [DecidableEq V]

private def U (R : ℝ → V → V → ℝ) (s t : ℝ) : Matrix V V ℝ :=
  (s / t) • (1 : Matrix V V ℝ) + (1 - s / t) • Matrix.of (R t)

private def Q (R : ℝ → V → V → ℝ) (s t : ℝ) : Matrix V V ℝ :=
  U R s t * U R s t

private theorem positive_bounds (h : Flow B π R K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (i j : V) : 0 ≤ U R s t i j ∧ U R s t i j ≤ (1 + Matrix.of (R t)) i j := by
  have ht := hs.trans_le hst
  have ha := (div_pos hs ht).le
  have hb := (div_le_one ht).mpr hst
  have hc : 0 ≤ (1 : Matrix V V ℝ) i j := by
    rw [Matrix.one_apply]
    split <;> norm_num
  have hd := (h.posR t ht i j).le
  simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha hc) (mul_nonneg (sub_nonneg.mpr hb) hd)
  · exact add_le_add (mul_le_of_le_one_left hc hb)
      (mul_le_of_le_one_left hd (sub_le_self _ ha))

private theorem U_mass (h : Flow B π R K) {s t : ℝ} (ht : 0 < t) (i : V) :
    ∑ j, U R s t i j = 1 := by
  simp only [U, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.massR t ht.le]
  simp [Matrix.one_apply]

private theorem Q_mass (h : Flow B π R K) {s t : ℝ} (ht : 0 < t) (i : V) :
    ∑ j, Q R s t i j = 1 := by
  simp only [Q, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, U_mass h ht, mul_one]

omit [DecidableEq V] in
private theorem Rsquare (h : Flow B π R K) {t : ℝ} (ht : 0 < t) :
    Matrix.of (R t) * Matrix.of (R t) = Matrix.of (K t) := by
  ext i j
  exact (h.square t ht.le i j).symm

private theorem envelope_eq (h : Flow B π R K) {t : ℝ} (ht : 0 < t) (i j : V) :
    ((1 + Matrix.of (R t)) * (1 + Matrix.of (R t))) i j = envelope R K t i j := by
  rw [add_mul, one_mul, mul_add, mul_one, Rsquare h ht]
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, envelope]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring

private theorem Q_upper (h : Flow B π R K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (i j : V) : Q R s t i j ≤ envelope R K t i j := by
  have hb := positive_bounds h hs hst
  rw [← envelope_eq h (hs.trans_le hst), Q, Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul (hb i k).2 (hb k j).2 (hb k j).1 ((hb i k).1.trans (hb i k).2)

private theorem AR (h : Flow B π R K) {t : ℝ} (ht : 0 < t) :
    A B π t * Matrix.of (R t) = 1 := by
  ext i j
  rw [A_col, Matrix.one_apply]
  by_cases hij : i = j <;>
    simpa only [Matrix.of_apply, hij, ↓reduceIte] using h.inverse t ht.le i j

private theorem A_affine (B : V → V → ℝ) (π : V → ℝ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    A B π s = (s / t) • A B π t + (1 - s / t) • (1 : Matrix V V ℝ) := by
  rw [A, A, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', add_right_comm, ← add_smul,
    show s / t + (1 - s / t) = 1 by ring, one_smul]

private theorem Q_formula (h : Flow B π R K) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Q R s t = (A B π s * A B π s) * (Matrix.of (R t) * Matrix.of (R t)) := by
  have h1 : A B π s * Matrix.of (R t) = U R s t := by
    rw [A_affine B π s ht, add_mul, Matrix.smul_mul, Matrix.smul_mul, AR h ht, one_mul, U]
  have h2 : Matrix.of (R t) * A B π s = U R s t := by
    rw [A_affine B π s ht, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      mul_eq_one_comm.mp (AR h ht), mul_one, U]
  calc
    _ = A B π s * (Matrix.of (R t) * A B π s) * Matrix.of (R t) := by
      rw [Q, ← mul_assoc (A B π s) (Matrix.of (R t)) (A B π s),
        mul_assoc (A B π s * Matrix.of (R t)), h1]
    _ = _ := by
      rw [h2, ← h1, ← mul_assoc, mul_assoc (A B π s * A B π s)]

private theorem square_cancel (h : Flow B π R K) {t : ℝ} (ht : 0 < t) :
    (Matrix.of (R t) * Matrix.of (R t)) * (A B π t * A B π t) = 1 := by
  have he := mul_eq_one_comm.mp (AR h ht)
  rw [mul_assoc, ← mul_assoc (Matrix.of (R t)) (A B π t), he, one_mul, he]

private theorem compose (h : Flow B π R K) (r : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Q R r t = Q R r s * Q R s t := by
  rw [Q_formula h r ht, Q_formula h r hs, Q_formula h s ht,
    mul_assoc (A B π r * A B π r), ← mul_assoc (Matrix.of (R s) * Matrix.of (R s)),
    square_cancel h hs, one_mul]

private theorem evolve (h : Flow B π R K) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Matrix.of (K t) = Matrix.of (K s) * Q R s t := by
  rw [← Rsquare h hs, ← Rsquare h ht, Q_formula h s ht, ← mul_assoc, square_cancel h hs, one_mul]

end Evolution

open Evolution

theorem exists_transitions {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}
    (h : Flow B π R K) : ∃ Q, Transitions R K Q := by
  classical
  refine ⟨fun s t i j => Q R s t i j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hs hst i j
    rw [Q, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (positive_bounds h hs hst i z).1 (positive_bounds h hs hst z j).1
  · intro s t hs hst i
    exact Q_mass h (hs.trans_le hst) i
  · intro s hs i j
    simp [Q, U, div_self hs.ne', Matrix.one_apply]
  · intro r s t hr hrs hst i j
    exact congrArg (fun M : Matrix V V ℝ => M i j)
      (Evolution.compose h r (hr.trans_le hrs) (hr.trans_le (hrs.trans hst)))
  · intro s t hs hst i j
    exact congrArg (fun M : Matrix V V ℝ => M i j)
      (Evolution.evolve h hs (hs.trans_le hst))
  · intro s t hs hst i j
    exact Q_upper h hs hst i j

end Lewis
