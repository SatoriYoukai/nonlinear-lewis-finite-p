import Lewis.ObstacleKKT
import Lewis.Entropy

/-! Squaring the diagonal multiplier in a Laplacian eigenbasis. -/

noncomputable section

namespace Lewis

variable {V : Type*}

def rootMap (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  e.constr ℝ (fun k => Real.sqrt (d k) • e k)

theorem rootMap_apply (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (k : V) :
    rootMap e d (e k) = Real.sqrt (d k) • e k :=
  e.constr_basis ℝ (fun l => Real.sqrt (d l) • e l) k

variable [Fintype V] {B : V → V → ℝ} {π : V → ℝ}

private def spectralLap (B : V → V → ℝ) (π : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := lap B π
  map_add' := by
    intro f g
    funext i
    simp only [lap, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  map_smul' := by
    intro c f
    funext i
    simp only [lap, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem rootMap_twice (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ k i, lap B π (e k) i = d k * e k i)
    (g : V → ℝ) : rootMap e d (rootMap e d g) = lap B π g := by
  have h : (rootMap e d).comp (rootMap e d) = spectralLap B π := by
    apply e.ext
    intro k
    rw [LinearMap.comp_apply, rootMap_apply, map_smul, rootMap_apply,
      smul_smul, Real.mul_self_sqrt (hd k)]
    exact funext fun i => (he k i).symm
  exact LinearMap.congr_fun h g

theorem rootMap_square (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ)
    (hd : ∀ k, 0 ≤ d k) (he : ∀ k i, lap B π (e k) i = d k * e k i)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (hsymm : ∀ a b, obsPair π a (rootMap e d b) = obsPair π b (rootMap e d a))
    (g : V → ℝ) : energy B g = 2 * ∑ i, π i * (rootMap e d g i) ^ 2 := by
  calc
    energy B g = 2 * (∑ i, π i * (lap B π g i * g i)) := by
      rw [green_identity hs hπ]
      simp only [energy, sq, mul_assoc]
    _ = 2 * obsPair π g (rootMap e d (rootMap e d g)) := by
      rw [rootMap_twice e d hd he]
      unfold obsPair
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 2 * obsPair π (rootMap e d g) (rootMap e d g) := by rw [hsymm g (rootMap e d g)]
    _ = _ := by simp only [obsPair, sq, mul_assoc]

end Lewis

