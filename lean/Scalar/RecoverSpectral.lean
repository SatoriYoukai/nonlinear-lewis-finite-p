import Scalar.Basic
import Scalar.RecoverWindow

/-! Diagonal representation of the dyadic synthesis operator.
No orthogonality normalization on the chosen eigenbasis is needed. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Lewis.Bridge.Recovery

variable {V : Type*} [Fintype V]
variable {B D : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

private def rowOp (P : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (Matrix.of P).mulVecLin

private theorem row_eigen (h : Flow B π R K) (v : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ i, lap B π v i = a * v i) (s : ℝ) (hs : 0 < s) :
    rowOp (K s) v = rho (s*a) • v :=
  eigenK h v a ha he s hs

private def layer (K : ℝ → V → V → ℝ) (t : ℝ) (H : (V → ℝ) →ₗ[ℝ] (V → ℝ)) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  Real.sqrt t • ((rowOp (K t)).comp (((rowOp (K t)) - (rowOp (K (2*t)))).comp H))

private theorem layer_eigen (h : Flow B π R K) (v : V → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ i, lap B π v i = a * v i) (t : ℝ) (ht : 0 < t)
    {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)} (hh : H v = Real.sqrt a • v) :
    layer K t H v = profile (t*a) • v := by
  rw [layer, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hh,
    map_smul, LinearMap.sub_apply, row_eigen h v a ha he t ht,
    row_eigen h v a ha he (2*t) (by positivity), ← sub_smul, map_smul, map_smul,
    row_eigen h v a ha he t ht, profile_eq (mul_nonneg ht.le ha), Real.sqrt_mul ht.le]
  simp only [smul_smul, mul_assoc]
  congr 1
  ring

private theorem layer_expansion (h : Flow B π R K)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) (f : V → ℝ) {t : ℝ} (ht : 0 < t)
    (i : V) :
    layer K t (rootMap e d) f i =
      ∑ k, (e.repr f k * e k i) * profile (t * d k) := by
  have hx := congrArg (layer K t (rootMap e d)) (e.sum_repr f)
  rw [← hx, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, layer_eigen h (e k) (d k) (hd k) (he k) t ht (rootMap_apply e d k)]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def window (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (f : V → ℝ) (n : ℕ)
    (u : ℝ) (i : V) : ℝ :=
  ∑ k, (e.repr f k * e k i) * block (scale n * d k) (n+n+1) u

theorem window_cont (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (f : V → ℝ)
    (n : ℕ) (i : V) : Continuous (fun u => window e d f n u i) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (block_cont _ _)

theorem window_eq (h : Flow B π R K)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) (f : V → ℝ) (n : ℕ) {u : ℝ}
    (hu : 0 < u) :
    window e d f n u =
      synthesis K (fun j => u * scale n * 2^j) (n+n+1)
        (fun j i => action (K (u * scale n * 2^j)) (rootMap e d f) i -
          action (K (u * scale n * 2^(j+1))) (rootMap e d f) i) := by
  funext i
  simp only [window, block, Finset.mul_sum, synthesis]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : 0 < u * scale n * 2^j := mul_pos (mul_pos hu (scale_pos n)) (by positivity)
  have ht2 : u * scale n * 2^(j+1) = 2 * (u * scale n * 2^j) := by
    rw [pow_succ]
    ring
  rw [ht2]
  calc
    _ = layer K (u * scale n * 2^j) (rootMap e d) f i := by
      rw [layer_expansion h e d hd he f ht i]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show u * (scale n * d k * 2^j) = u * scale n * 2^j * d k by ring]
    _ = _ := rfl

theorem zero_mode (hg : Graph B D) (hπ : ∀ i, 0 < π i) (v : V → ℝ)
    (hv : ∀ i, lap B π v i = 0) (i j : V) : v i = v j := by
  by_cases hij : i = j
  · rw [hij]
  have hz := green_identity hg.bsymm hπ v v
  simp only [hv, zero_mul, mul_zero, Finset.sum_const_zero] at hz
  have hn (a b : V) : 0 ≤ B a b * (v a - v b) * (v a - v b) := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hg.bnn a b) (sq_nonneg _)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b))).mp hz.symm i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hi j (Finset.mem_univ j)
  rw [mul_assoc, ← sq] at hj
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hj).resolve_left (hg.bpos i j hij).ne'))

end Lewis.Bridge.Recovery
