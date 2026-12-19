import Lewis.Defs

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]

def envelope (R K : ℝ → V → V → ℝ) (t : ℝ) (i j : V) : ℝ :=
  (by classical exact if i = j then (1 : ℝ) else 0) + 2 * R t i j + K t i j

/-- Positive-time Markov transitions of the squared resolvents. -/
structure Transitions (R K : ℝ → V → V → ℝ) (Q : ℝ → ℝ → V → V → ℝ) : Prop where
  nonneg : ∀ s t, 0 < s → s ≤ t → ∀ i j, 0 ≤ Q s t i j
  mass : ∀ s t, 0 < s → s ≤ t → ∀ i, ∑ j, Q s t i j = 1
  diag : ∀ s, 0 < s → ∀ (i j : V), Q s s i j =
    (by classical exact if i = j then (1 : ℝ) else 0)
  comp : ∀ r s t, 0 < r → r ≤ s → s ≤ t → ∀ i j,
    Q r t i j = ∑ z, Q r s i z * Q s t z j
  evolve : ∀ s t, 0 < s → s ≤ t → ∀ i j,
    K t i j = ∑ z, K s i z * Q s t z j
  upper : ∀ s t, 0 < s → s ≤ t → ∀ i j, Q s t i j ≤ envelope R K t i j

end Lewis
