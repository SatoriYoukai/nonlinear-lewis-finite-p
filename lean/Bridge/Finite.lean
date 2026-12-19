import Bridge.Comparison
import Bridge.Perturb

/-!
# Conditional comparison of discrete vector energies

The only analytic hypothesis in `finite_comparison` is the scalar
large-exponent Riesz estimate. Both the vertex and the coordinate spaces
are finite, with no restriction on their sizes or on repeated vectors.
The graph weights are symmetric, nonnegative and zero on the diagonal.
-/

noncomputable section
namespace Lewis.Bridge

/-- The constant in the scalar estimate is independent of the graph. -/
def LargeAt (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [Nontrivial V], HighScalar V r C

/-- The constant precedes all vertex sets, dimensions, edge weights and vectors. -/
def ComparisonAt (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V W : Type) [Fintype V] [Nontrivial V] [Fintype W]
    (B D : V → V → ℝ), (∀ i j, 0 ≤ B i j) → (∀ i j, B i j = B j i) →
      (∀ i, B i i = 0) → (∀ i j, 0 ≤ D i j) → (∀ i j, D i j = D j i) →
      (∀ i, D i i = 0) → Dominates B D → ∀ F : W → V → ℝ,
        mass D (distP p F) ≤
          C * Real.log (Fintype.card V) ^ |1 - 2 / p| * mass B (distP p F)

private theorem mass_two {V W : Type*} [Fintype V] [Fintype W]
    (B : V → V → ℝ) (F : W → V → ℝ) :
    mass B (distP 2 F) = ∑ k, energy B (F k) := by
  have h (i j : V) : distP 2 F i j ^ 2 = ∑ k, (F k i - F k j)^2 := by
    unfold distP
    rw [← Real.rpow_two, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    simp only [Real.rpow_two, sq_abs]
  unfold mass energy
  rw [Finset.sum_comm (f := fun k i => ∑ j, B i j * (F k i - F k j)^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun k j => B i j * (F k i - F k j)^2)]
  simp only [h, Finset.mul_sum]

theorem comparison_two : ComparisonAt 2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro V W _ _ _ B D _ _ _ _ _ _ hdom F
  rw [mass_two D F, mass_two B F, div_self (by norm_num : (2 : ℝ) ≠ 0),
    sub_self, abs_zero, Real.rpow_zero, one_mul, one_mul]
  exact Finset.sum_le_sum fun k _ => hdom (F k)

theorem comparison_above {p : ℝ} (hp : 2 < p) (hi : LargeAt p) : ComparisonAt p := by
  have hp' : 1 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent hp'
  obtain ⟨C, hc, hi⟩ := hi
  have hpos : 0 < bigCost p (Real.conjExponent p) C := by
    have := hpq.symm.sub_one_pos
    unfold bigCost dualCost
    positivity
  refine ⟨bigCost p (Real.conjExponent p) C ^ (2 / p), Real.rpow_pos_of_pos hpos _, ?_⟩
  intro V W _ _ _ B D hb hs hb0 hd hds hd0 hdom F
  exact perturb hp' _ (fun h G hg => above h hpq hp hc (hi V) G hg)
    hb hs hb0 hd hds hd0 hdom F

theorem comparison_below {p : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hi : LargeAt (Real.conjExponent p)) : ComparisonAt p := by
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨C, hc, hi⟩ := hi
  have hpos : 0 < smallCost p (Real.conjExponent p) C := by
    have := hpq.sub_one_pos
    unfold smallCost dualCost
    positivity
  refine ⟨smallCost p (Real.conjExponent p) C ^ (2 / p), Real.rpow_pos_of_pos hpos _, ?_⟩
  intro V W _ _ _ B D hb hs hb0 hd hds hd0 hdom F
  exact perturb hp _ (fun h G hg => below h hpq hp' hc (hi V) G hg)
    hb hs hb0 hd hds hd0 hdom F

/-- Reduction of the vector comparison at all finite p > 1 to the single
family of scalar inequalities of §5. The p = 2 branch is unconditional. -/
theorem finite_comparison (high : ∀ r : ℝ, 2 < r → LargeAt r) :
    ∀ p : ℝ, 1 < p → ComparisonAt p := by
  intro p hp
  rcases lt_trichotomy p 2 with h | h | h
  · have hpq := Real.HolderConjugate.conjExponent hp
    have hh : 2 < Real.conjExponent p := by
      rw [hpq.conjugate_eq, lt_div_iff₀ hpq.sub_one_pos]
      linarith
    exact comparison_below hp h (high _ hh)
  · subst p
    exact comparison_two
  · exact comparison_above h (high p h)

end Lewis.Bridge
