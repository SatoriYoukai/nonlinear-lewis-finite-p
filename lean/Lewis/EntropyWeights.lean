import Lewis.Entropy
import Lewis.Resolvent
import Lewis.Weights

/-! The total entropy budget for every dominated graph, with genuine positive,
integrable weights on every pair of distinct vertices. -/

noncomputable section

open MeasureTheory

namespace Lewis

variable {V : Type*} [Fintype V] [Nonempty V]

/-- The entropy weights of a **single** squared resolvent control the energy of
*every* nonnegative graph dominated by B. In the symmetric case each unordered
pair is counted twice in the sum, giving the coefficient 4 in the paper. -/
theorem entropy_weights (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i) :
    ∃ R K, Flow B π R K ∧
      (∀ i j, i ≠ j → IntegrableOn (fun t => gap K t i j) (Set.Ioi 0) ∧
        0 < weight K i j) ∧
      ∀ D : V → V → ℝ, (∀ i j, 0 ≤ D i j) → Dominates B D →
        2 * (∑ i, ∑ j, D i j * weight K i j) ≤ (∑ i, π i) * Real.log (Fintype.card V) := by
  obtain ⟨R, K, h⟩ := exists_flow B π hb hb' hπ
  have b := entropy_integral h hb hs hπ (D := B) (fun _ => le_rfl)
  refine ⟨R, K, h, (weights_of_bounds h hb hb' b b hb).1, ?_⟩
  intro D hd hdom
  exact (weights_of_bounds h hb hb' b (entropy_integral h hb hs hπ hdom) hd).2

end Lewis
