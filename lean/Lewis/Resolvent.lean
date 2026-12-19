import Lewis.Defs

/-! The resolvent and its square on a finite graph with positive off-diagonal rates. -/

noncomputable section

namespace Lewis

open scoped Matrix Matrix.Norms.Operator

variable {V : Type*} [Fintype V]

namespace Resolvent

variable (B : V → V → ℝ) (π : V → ℝ)

private theorem min_lap (hb : ∀ i j, 0 ≤ B i j) (hπ : ∀ i, 0 < π i)
    (f : V → ℝ) (k : V) (hk : ∀ j, f k ≤ f j) : lap B π f k ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (hπ k)).le
  exact Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hb k j) (sub_nonpos.mpr (hk j))

private theorem strict_pos (hb : ∀ i j, 0 ≤ B i j)
    (hb' : ∀ i j, i ≠ j → 0 < B i j) (hπ : ∀ i, 0 < π i)
    {t : ℝ} (ht : 0 < t) (f : V → ℝ) (z : V)
    (he : ∀ i, f i + t * lap B π f i = (by classical exact if i = z then (1 : ℝ) else 0))
    (i : V) : 0 < f i := by
  classical
  have : Nonempty V := ⟨z⟩
  obtain ⟨k, hk⟩ := Finite.exists_min f
  refine lt_of_lt_of_le ?_ (hk i)
  by_contra! hn
  have hkz : f k < f z := by
    by_contra! hz
    have hz' := min_lap B π hb hπ f z (fun j => hz.trans (hk j))
    have hez := he z
    rw [if_pos rfl] at hez
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hz']
  have hneg : lap B π f k < 0 := by
    apply mul_neg_of_pos_of_neg (inv_pos.mpr (hπ k))
    refine lt_of_lt_of_eq (Finset.sum_lt_sum (g := fun _ : V => (0 : ℝ)) ?_ ?_) (by simp)
    · exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (hb k j) (sub_nonpos.mpr (hk j))
    · exact ⟨z, Finset.mem_univ _, mul_neg_of_pos_of_neg
        (hb' k z (ne_of_apply_ne f hkz.ne)) (sub_neg.mpr hkz)⟩
  have hek := he k
  rw [if_neg (ne_of_apply_ne f hkz.ne)] at hek
  linarith [mul_neg_of_pos_of_neg ht hneg]

variable [DecidableEq V]

def L : Matrix V V ℝ :=
  Matrix.diagonal (fun i => (π i)⁻¹) *
    (Matrix.diagonal (fun i => ∑ j, B i j) - Matrix.of B)

theorem L_apply (f : V → ℝ) (i : V) :
    (L B π *ᵥ f) i = lap B π f i := by
  rw [L, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.sub_mulVec,
    Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.of_apply, lap, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

def A (t : ℝ) : Matrix V V ℝ := 1 + t • L B π

private theorem A_apply (t : ℝ) (f : V → ℝ) (i : V) :
    (A B π t *ᵥ f) i = f i + t * lap B π f i := by
  rw [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_apply]

private theorem A_unit [Nonempty V] (hb : ∀ i j, 0 ≤ B i j)
    (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 ≤ t) : IsUnit (A B π t) := by
  have cmp (f g : V → ℝ) (h : A B π t *ᵥ f = A B π t *ᵥ g) (i : V) :
      g i ≤ f i := by
    obtain ⟨k, hk⟩ := Finite.exists_min (f - g)
    have hz : A B π t *ᵥ (f - g) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hz' := congrFun hz k
    rw [A_apply, Pi.zero_apply] at hz'
    have hm := mul_nonpos_of_nonneg_of_nonpos ht (min_lap B π hb hπ (f - g) k hk)
    exact sub_nonneg.mp (le_trans (by linarith : 0 ≤ (f - g) k) (hk i))
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  exact funext fun i => le_antisymm (cmp g f h.symm i) (cmp f g h i)

private def R (t : ℝ) : Matrix V V ℝ := Ring.inverse (A B π t)

omit [DecidableEq V] in
private theorem mass (M : Matrix V V ℝ) (hm : M *ᵥ (1 : V → ℝ) = 1) (i : V) :
    ∑ j, M i j = 1 := by
  simpa only [Matrix.mulVec_apply_eq_sum, Pi.one_apply, mul_one] using congrFun hm i

private theorem R_one (t : ℝ) (hu : IsUnit (A B π t)) : R B π t *ᵥ (1 : V → ℝ) = 1 := by
  have ha : A B π t *ᵥ (1 : V → ℝ) = 1 := by
    funext i
    rw [A_apply]
    simp [lap]
  calc
    _ = R B π t *ᵥ (A B π t *ᵥ (1 : V → ℝ)) := by rw [ha]
    _ = 1 := by rw [Matrix.mulVec_mulVec, R, Ring.inverse_mul_cancel _ hu, Matrix.one_mulVec]

private theorem R_comm (t : ℝ) (hu : IsUnit (A B π t)) :
    R B π t * L B π = L B π * R B π t := by
  have h : A B π t * L B π = L B π * A B π t := by
    rw [A, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
  calc
    _ = R B π t * (L B π * A B π t) * R B π t := by
      rw [mul_assoc, mul_assoc, R, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = L B π * R B π t := by
      rw [← h, ← mul_assoc (R B π t) (A B π t), R, Ring.inverse_mul_cancel _ hu, one_mul]

private theorem R_deriv (t : ℝ) (hu : IsUnit (A B π t)) :
    HasDerivAt (R B π) (-(L B π * (R B π t * R B π t))) t := by
  have hd : HasDerivAt (A B π) (L B π) t := by
    simpa only [A, one_smul] using!
      (((hasDerivAt_id' t).smul_const (L B π)).const_add (1 : Matrix V V ℝ))
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix V V ℝ) (R B π t) (R B π t))
      (A B π t) := by
    simpa only [R, ← Ring.inverse_unit hu.unit, hu.unit_spec] using!
      (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit)
  have h := hi.comp_hasDerivAt t hd
  change HasDerivAt (R B π) (-(R B π t * L B π * R B π t)) t at h
  rw [R_comm B π t hu, mul_assoc] at h
  exact h

theorem A_col (t : ℝ) (M : Matrix V V ℝ) (i z : V) :
    (A B π t * M) i z = M i z + t * lap B π (fun j => M j z) i :=
  A_apply B π t (fun j => M j z) i

private theorem R_inverse (t : ℝ) (hu : IsUnit (A B π t)) (i z : V) :
    R B π t i z + t * lap B π (fun j => R B π t j z) i =
      (by classical exact if i = z then (1 : ℝ) else 0) := by
  rw [← A_col, R, Ring.mul_inverse_cancel _ hu, Matrix.one_apply]

private theorem R_flux (t : ℝ) (hu : IsUnit (A B π t)) (i z : V) :
    R B π t i z - (R B π t * R B π t) i z =
      t * lap B π (fun j => (R B π t * R B π t) j z) i := by
  have h := A_col B π t (R B π t * R B π t) i z
  have he : A B π t * R B π t = 1 := Ring.mul_inverse_cancel _ hu
  rw [← mul_assoc, he, one_mul] at h
  rw [h, add_sub_cancel_left]

end Resolvent

open Resolvent

theorem exists_flow [Nonempty V] (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hπ : ∀ i, 0 < π i) : ∃ R K, Flow B π R K := by
  classical
  have hu := fun (t : ℝ) (ht : 0 ≤ t) => A_unit B π hb hπ ht
  have hp (t : ℝ) (ht : 0 < t) (i z : V) : 0 < R B π t i z :=
    strict_pos B π hb hb' hπ ht (fun j => R B π t j z) z
      (fun j => R_inverse B π t (hu t ht.le) j z) i
  refine ⟨(fun t i z => R B π t i z), (fun t i z => (R B π t * R B π t) i z),
    ?_, ?_, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht i z
    exact R_inverse B π t (hu t ht) i z
  · intro t _ i z
    rfl
  · intro t ht i z
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun j _ => mul_pos (hp t ht i j) (hp t ht j z))
      Finset.univ_nonempty
  · intro t ht i
    exact mass _ (R_one B π t (hu t ht)) i
  · intro t ht i
    refine mass (R B π t * R B π t) ?_ i
    rw [← Matrix.mulVec_mulVec, R_one B π t (hu t ht), R_one B π t (hu t ht)]
  · intro t ht i z
    have hc := (R_deriv B π t (hu t ht)).continuousAt
    let e := (Matrix.entryLinearMap ℝ ℝ i z).toContinuousLinearMap
    exact e.continuous.continuousAt.comp (x := t) hc
  · intro t ht i z
    have hc := (R_deriv B π t (hu t ht)).continuousAt
    let e := (Matrix.entryLinearMap ℝ ℝ i z).toContinuousLinearMap
    exact e.continuous.continuousAt.comp (x := t) (hc.mul hc)
  · intro t ht i z
    let e := (Matrix.entryLinearMap ℝ ℝ i z).toContinuousLinearMap
    have hd := R_deriv B π t (hu t ht.le)
    rw [← Resolvent.L_apply]
    exact (e.hasFDerivAt (x := R B π t)).comp_hasDerivAt t hd
  · intro t ht i z
    exact R_flux B π t (hu t ht.le) i z

end Lewis
