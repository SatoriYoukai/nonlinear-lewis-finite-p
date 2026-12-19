import Lewis.Entropy

/-! A real eigenbasis for the weighted Laplacian, by diagonal conjugation. -/

noncomputable section

namespace Lewis

open scoped Matrix

variable {V : Type*} [Fintype V]

namespace WeightedSpectrum

private def rescale (d : V → ℝ) (hd : ∀ i, d i ≠ 0) :
    EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) where
  toFun x i := d i * x i
  invFun f := WithLp.toLp 2 (fun i => (d i)⁻¹ * f i)
  left_inv x := by
    ext i
    exact inv_mul_cancel_left₀ (hd i) (x i)
  right_inv f := by
    funext i
    exact mul_inv_cancel_left₀ (hd i) (f i)
  map_add' x y := by
    funext i
    exact mul_add (d i) (x i) (y i)
  map_smul' r x := by
    funext i
    exact mul_left_comm (d i) r (x i)

private theorem eigen_nonneg (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (f : V → ℝ) (hf : f ≠ 0) (a : ℝ) (ha : ∀ i, lap B π f i = a * f i) :
    0 ≤ a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  have hp : 0 < ∑ j, π j * (f j)^2 := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hπ j).le (sq_nonneg _)) ?_
    exact ⟨i, Finset.mem_univ _, mul_pos (hπ i) (sq_pos_of_ne_zero hi)⟩
  have he : 2 * (a * ∑ j, π j * (f j)^2) =
      ∑ i, ∑ j, B i j * (f i - f j) * (f i - f j) := by
    rw [← green_identity hs hπ, Finset.mul_sum _ _ a]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha]
    ring
  have hz : 0 ≤ 2 * (a * ∑ j, π j * (f j)^2) := by
    rw [he]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hb j k) (sq_nonneg _)
  by_contra! hn
  exact hz.not_gt (mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hn hp))

variable [DecidableEq V]

private def symLap (B : V → V → ℝ) (d : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal d * (Matrix.diagonal (fun i => ∑ j, B i j) - Matrix.of B) *
    Matrix.diagonal d

private theorem symLap_hermitian (B : V → V → ℝ) (hs : ∀ i j, B i j = B j i)
    (d : V → ℝ) : (symLap B d).IsHermitian := by
  have hb : (Matrix.of B).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simpa only [Matrix.of_apply, star_trivial] using hs j i
  have hw := (Matrix.isHermitian_diagonal (fun i => ∑ j, B i j)).sub hb
  have hh := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.diagonal d) hw
  rw [(Matrix.isHermitian_diagonal d).eq] at hh
  exact hh

private theorem weighted_apply (B : V → V → ℝ) (π d : V → ℝ)
    (hd : ∀ i, d i * d i = (π i)⁻¹) (x : V → ℝ) (i : V) :
    lap B π (fun j => d j * x j) i = d i * (symLap B d *ᵥ x) i := by
  have he : Matrix.diagonal d *ᵥ x = (fun j => d j * x j) :=
    funext fun j => Matrix.mulVec_diagonal d x j
  rw [symLap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he,
    Matrix.mulVec_diagonal, ← mul_assoc, hd, Matrix.sub_mulVec,
    Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, lap, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

end WeightedSpectrum

open WeightedSpectrum

theorem exists_spectral_basis [Nonempty V] (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i) :
    ∃ (e : Module.Basis V ℝ (V → ℝ)) (ev : V → ℝ),
      (∀ k, 0 ≤ ev k) ∧ (∀ k i, lap B π (e k) i = ev k * e k i) := by
  classical
  let d := fun i => (Real.sqrt (π i))⁻¹
  have hd (i : V) : d i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hπ i)).ne'
  have hsq (i : V) : d i * d i = (π i)⁻¹ := by
    rw [← sq, show d i = (Real.sqrt (π i))⁻¹ by rfl, inv_pow, Real.sq_sqrt (hπ i).le]
  have hm := symLap_hermitian B hs d
  let e := hm.eigenvectorBasis.toBasis.map (rescale d hd)
  have he (k i : V) : lap B π (e k) i = hm.eigenvalues k * e k i := by
    have hk := congrFun (hm.mulVec_eigenvectorBasis k) i
    rw [Pi.smul_apply, smul_eq_mul] at hk
    change lap B π (fun j => d j * hm.eigenvectorBasis k j) i =
      hm.eigenvalues k * (d i * hm.eigenvectorBasis k i)
    rw [weighted_apply B π d hsq (hm.eigenvectorBasis k) i, hk, mul_left_comm]
  exact ⟨e, hm.eigenvalues,
    fun k => eigen_nonneg B π hb hs hπ (e k) (e.ne_zero k) _ (he k), he⟩

end Lewis
