import Lewis.ObstacleBound
import Lewis.SpectralBasis
import Lewis.SpectralBridge

/-!
# The small-exponent obstacle estimate on weighted finite graphs

The square root is given in a real eigenbasis, with the nonnegative square
root of each eigenvalue. It is constructed before the dominated edge
weights, the radii, the exponent, and the scalar function are specified.
The ordered double sum gives twice the corresponding unordered-edge bound.
-/

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V] [Nonempty V]

theorem small_exponent (B : V → V → ℝ) (π : V → ℝ)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i) :
    ∃ (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ),
      (∀ k, 0 ≤ d k) ∧ (∀ k i, lap B π (e k) i = d k * e k i) ∧
      (∀ g, rootMap e d (rootMap e d g) = lap B π g) ∧
      ObstacleOperator B π (rootMap e d) ∧
      ∀ D ρ : V → V → ℝ,
        (∀ i j, 0 ≤ D i j) → (∀ i j, D i j = D j i) →
        (∀ i j, 0 < D i j → 0 < ρ i j) → (∀ i j, ρ i j = ρ j i) →
        Dominates B D → (∀ i, ∑ j, D i j * ρ i j ^ 2 ≤ π i) →
        ∀ q : ℝ, 1 < q → q < 2 → ∀ f : V → ℝ,
        (∑ i, ∑ j, D i j * ρ i j ^ 2 * |(f i - f j) / ρ i j| ^ q) ≤
          4 / (q - 1) * (∑ i, π i * |rootMap e d f i| ^ q) := by
  obtain ⟨R, K, h⟩ := exists_flow B π hb hb' hπ
  obtain ⟨e, d, hd, he⟩ := exists_spectral_basis B π hb hs hπ
  have hH := root_operator h hs hπ e d hd he
  refine ⟨e, d, hd, he, rootMap_twice e d hd he, hH, ?_⟩
  intro D ρ hD hDs hρ hρs hdom hrow q hq hq' f
  exact obstacle_operator_bound hH hD hDs hρ hρs hπ hdom hrow hq hq' f

end Lewis
