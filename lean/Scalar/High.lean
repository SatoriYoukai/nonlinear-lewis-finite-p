import Bridge
import Scalar.MaxTheta
import Scalar.PathEstimate
import Scalar.Quadratic
import Scalar.Recover
import Scalar.Synth
import Scalar.UnSquare

/-!
# The weighted scalar estimate and the finite comparison

The constant in the weighted scalar inequality is chosen before the graph,
positive vertex mass, spectral basis, flow and test function.
-/

noncomputable section
namespace Lewis.Bridge

/-- The upper range of scalar estimates, with ordered-pair energies. -/
theorem large_at (r : ℝ) (hr : 2 < r) : LargeAt r := by
  let q := r / 2
  let a := q / (q - 1)
  have hq : 1 < q := by unfold q; linarith
  have ha : 1 < a := by
    unfold a
    rw [lt_div_iff₀ (by linarith : 0 < q - 1)]
    linarith
  let C := (a / (a - 1)) ^ a
  have hC : 0 < C := Real.rpow_pos_of_pos
    (div_pos (zero_lt_one.trans ha) (sub_pos.mpr ha)) _
  obtain ⟨A, hA, theta⟩ := theta_est.{0} hq hC
  obtain ⟨T, hT, syn⟩ := synth_est.{0} hr hA
  obtain ⟨L, hL, finish⟩ := recover.{0} hr (mul_pos hT (squareConst_pos hr))
  refine ⟨L, hL, ?_⟩
  intro V _ _ B D π hG hπ e d hd he R K h
  apply finish B D π hG hπ e d hd he R K h
  have b := entropy_integral h hG.bnn hG.bsymm hπ (D := B) (fun _ => le_rfl)
  have hi := (weights_of_bounds h hG.bnn hG.bpos b b hG.bnn).1
  intro u hu n f
  let t (j : ℕ) := u * 2^j
  have ht (j : ℕ) : 0 < t j := by unfold t; positivity
  have hs (j : ℕ) : t (j+1) = 2 * t j := by unfold t; rw [pow_succ]; ring
  have hm : Monotone t := monotone_nat_of_le_succ fun j => by rw [hs]; linarith [ht j]
  let g (j : ℕ) (i : V) := action (K (t j)) f i - action (K (t (j+1))) f i
  have hk := kernel_max h hG.bsymm hπ ha t ht hm n
  have hv := unsquare (C := C) ha hπ h t ht n (fun v hv =>
    kernel_max h hG.bsymm hπ ha (fun j => v * t j) (fun j => mul_pos hv (ht j))
      (fun _ _ hij => mul_le_mul_of_nonneg_left (hm hij) hv.le) n)
  have hth := theta B π R K hG.bsymm hπ h t ht n hk hv g
  have hl := energy_synthesis hG hπ h e d hd he t ht hs (n+1)
  refine (syn B D π R K hG hπ h hi t ht hs n hl g hth).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_square h hG.bsymm hπ hr t ht hm n f) hT.le

/-- Finite-coordinate graph comparison for every real exponent above one.
Sparse supply and demand graphs and coincident vectors are allowed. -/
theorem comparison_all (p : ℝ) (hp : 1 < p) : ComparisonAt p :=
  finite_comparison large_at p hp

end Lewis.Bridge
