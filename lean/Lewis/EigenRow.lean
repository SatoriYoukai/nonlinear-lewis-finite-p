import Lewis.Reversible
import Lewis.Resolvent

/-! The action of the resolvent on a Laplacian eigenvector. -/

noncomputable section
open scoped Matrix

namespace Lewis

variable {V : Type*} [Fintype V]
variable {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

theorem eigen_row (h : Flow B π R K) (v : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ i, lap B π v i = a * v i) (s : ℝ) (hs : 0 < s) :
    v - rowMap (R (s^2)) v = (s^2 * (a / (1 + s^2 * a))) • v := by
  classical
  have ht : 0 < s^2 := pow_pos hs _
  have hden : 0 < 1 + s^2 * a := add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht.le ha)
  have har : Resolvent.A B π (s^2) * Matrix.of (R (s^2)) = 1 := by
    ext i j
    rw [Resolvent.A_col, Matrix.one_apply]
    by_cases hij : i = j <;>
      simpa only [Matrix.of_apply, hij, ↓reduceIte] using h.inverse (s^2) ht.le i j
  have hv : Resolvent.A B π (s^2) *ᵥ v = (1 + s^2 * a) • v := by
    funext i
    rw [Resolvent.A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Resolvent.L_apply, he]
    ring
  have hx : (1 + s^2 * a) • (Matrix.of (R (s^2)) *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec, mul_eq_one_comm.mp har,
      Matrix.one_mulVec]
  funext i
  have hy := congrFun hx i
  rw [Pi.smul_apply, smul_eq_mul] at hy
  change v i - (Matrix.of (R (s^2)) *ᵥ v) i = (s^2 * (a / (1 + s^2 * a))) * v i
  rw [← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hden.ne']
  linarith only [hy]

end Lewis
