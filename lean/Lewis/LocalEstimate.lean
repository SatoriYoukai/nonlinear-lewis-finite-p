import Lewis.EntropyWeights
import Lewis.Evolution
import Lewis.Synthesis
import Lewis.Cutoff

/-!
# Entropy weights and the local synthesis estimate on the same graph

No auxiliary flow, transition kernels or analytic bounds are assumed.
The graph is finite with positive weights on all off-diagonal pairs.
The normalized edge estimates below are (7) and its consequence for
the good part cut off by the threshold c. Taking c = α² gives 8α².
-/

noncomputable section
open MeasureTheory

namespace Lewis

variable {V : Type*} [Fintype V] [Nonempty V]

theorem local_estimate (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i) :
    ∃ R K, Flow B π R K ∧
      (∀ i j, i ≠ j → IntegrableOn (fun s => gap K s i j) (Set.Ioi 0) ∧
        0 < weight K i j) ∧
      (∀ D : V → V → ℝ, (∀ i j, 0 ≤ D i j) → Dominates B D →
        2 * (∑ i, ∑ j, D i j * weight K i j) ≤ (∑ i, π i) * Real.log (Fintype.card V)) ∧
      ∀ t : ℕ → ℝ, (∀ k, 0 < t k) → (∀ k, 2 * t k ≤ t (k+1)) →
      ∀ (n : ℕ) (g : ℕ → V → ℝ) (x y : V), x ≠ y →
        ((synthesis K t (n+1) g x - synthesis K t (n+1) g y) / Real.sqrt (weight K x y))^2 ≤
          4 * (varianceSum K t (n+1) g x + varianceSum K t (n+1) g y) ∧
        ∀ c : ℝ, 0 ≤ c →
          let u := goodPart R K t n g c
          ((synthesis K t (n+1) u x - synthesis K t (n+1) u y) /
            Real.sqrt (weight K x y))^2 ≤ 8 * c := by
  obtain ⟨R, K, h, hi, he⟩ := entropy_weights B π hb hb' hs hπ
  obtain ⟨Q, hq⟩ := exists_transitions h
  refine ⟨R, K, h, hi, he, ?_⟩
  intro t ht hstep n g x y hxy
  have hm : Monotone t := monotone_nat_of_le_succ fun k => by
    linarith only [hstep k, ht k]
  have point := synthesis_pointwise h hq x y (hi x y hxy).1 (hi x y hxy).2 t ht hstep (n+1)
  refine ⟨point g, ?_⟩
  intro c hc
  let u := goodPart R K t n g c
  have hv (i : V) : varianceSum K t (n+1) u i ≤ c :=
    cutoff_bound h hq t ht hm n g hc i
  exact (point u).trans (by linarith only [hv x, hv y])

end Lewis
