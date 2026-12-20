import Embed.Defs

noncomputable section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace Lewis.Bridge

private def euclideanCell {n : ℕ} (i : Fin n) : Set ℝ :=
  Ioc ((i.val : ℝ) / ((n : ℝ) + 1)) (((i.val : ℝ) + 1) / ((n : ℝ) + 1))

private theorem euclideanCell_measurable {n : ℕ} (i : Fin n) :
    MeasurableSet (euclideanCell i) := measurableSet_Ioc

private theorem euclideanCell_subset {n : ℕ} (i : Fin n) :
    euclideanCell i ⊆ Icc (0 : ℝ) 1 := by
  intro z hz
  change (i.val : ℝ) / ((n : ℝ) + 1) < z ∧ z ≤ ((i.val : ℝ) + 1) / ((n : ℝ) + 1) at hz
  have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  exact ⟨(by positivity : 0 ≤ (i.val : ℝ) / ((n : ℝ) + 1)).trans hz.1.le,
    hz.2.trans ((div_le_one (by positivity)).mpr (add_le_add_left hi 1))⟩

private theorem euclideanCell_measure {n : ℕ} (i : Fin n) :
    unitMass (euclideanCell i) = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
  rw [unitMass, Measure.restrict_apply (euclideanCell_measurable i),
    Set.inter_eq_left.mpr (euclideanCell_subset i), euclideanCell, Real.volume_Ioc, ← sub_div,
    add_sub_cancel_left, one_div]

private theorem euclideanCell_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (euclideanCell i) (euclideanCell j) := by
  have he (k l : Fin n) (hkl : k < l) : Disjoint (euclideanCell k) (euclideanCell l) := by
    have hnat : k.val + 1 ≤ l.val := Nat.succ_le_of_lt hkl
    have hreal : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hnat
    exact Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hreal (by positivity))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact he i j hlt
  · exact (he j i hgt).symm

/-- Real finite-coordinate Euclidean space embeds isometrically into the target
    Hilbert space of real square-integrable functions on the unit interval. -/
theorem euclidean (W : Type) [Fintype W] :
    ∃ J : (W → ℝ) → HilbertTarget, ∀ x y : W → ℝ,
      dist (J x) (J y)^2 = ∑ i, (x i - y i)^2 := by
  classical
  let d : ℝ := (Fintype.card W : ℝ) + 1
  let I (i : W) := euclideanCell (Fintype.equivFin W i)
  have hd : 0 < d := by dsimp [d]; positivity
  have hI (i : W) : MeasurableSet (I i) := euclideanCell_measurable _
  have hmass (i : W) : unitMass (I i) = ENNReal.ofReal d⁻¹ := euclideanCell_measure _
  have hfin (i : W) : unitMass (I i) ≠ ⊤ := by
    rw [hmass i]
    exact ENNReal.ofReal_ne_top
  have hreal (i : W) : unitMass.real (I i) = d⁻¹ := by
    rw [measureReal_def, hmass i, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)]
  let e (i : W) : HilbertTarget := indicatorConstLp 2 (hI i) (hfin i) (Real.sqrt d)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [e]
    rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) (hI i) (hI j) (hfin i) (hfin j)]
    by_cases hij : i = j
    · subst j
      rw [Set.inter_self, hreal i, if_pos rfl, smul_eq_mul, real_inner_self_eq_norm_sq,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg d), Real.sq_sqrt hd.le,
        inv_mul_cancel₀ hd.ne']
    · have he' : Disjoint (I i) (I j) := euclideanCell_disjoint ((Fintype.equivFin W).injective.ne hij)
      rw [Set.disjoint_iff_inter_eq_empty.mp he', measureReal_empty, zero_smul, if_neg hij]
  let J (x : W → ℝ) : HilbertTarget := ∑ i, x i • e i
  refine ⟨J, fun x y => ?_⟩
  have hsub : J x - J y = ∑ i, (x i - y i) • e i := by
    simp only [J, sub_smul, Finset.sum_sub_distrib]
  rw [dist_eq_norm, hsub, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, he.inner_right_fintype (fun k => x k - y k), pow_two]

end Lewis.Bridge
