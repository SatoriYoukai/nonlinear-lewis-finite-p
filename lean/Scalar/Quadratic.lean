import Scalar.Frame
import Scalar.Basic

/-! Uniform squared-energy estimate on a finite dyadic window. -/

noncomputable section
namespace Lewis.Bridge

private def multiplier (t a : ℝ) :=
  Real.sqrt t * (((1 + t * a)^2)⁻¹ * Real.sqrt a)

private theorem multiplier_le {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    multiplier t a ^ 2 ≤ 2 * ((1 + t * a)⁻¹ - (1 + 2 * t * a)⁻¹) := by
  rw [multiplier, mul_pow, Real.sq_sqrt ht.le, mul_pow, Real.sq_sqrt ha, inv_pow]
  have h : 0 < 1 + t * a := by positivity
  have h' : 0 < 1 + 2 * t * a := by positivity
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem multiplier_sum (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (hs : ∀ j, t (j+1) = 2 * t j) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∑ j ∈ Finset.range n, multiplier (t j) a ^ 2) ≤ 2 := by
  let l (j : ℕ) := (1 + t j * a)⁻¹
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2 * (l j - l (j+1)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [l, hs] using multiplier_le (ht j) ha
    _ = 2 * (l 0 - l n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 2 := by
      have h0 : l 0 ≤ 1 := inv_le_one_of_one_le₀ (by have := ht 0; exact le_add_of_nonneg_right (by positivity))
      have hn : 0 ≤ l n := by unfold l; have := ht n; positivity
      linarith

variable {V : Type*} [Fintype V] {B D : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ}

theorem energy_synthesis (hG : Graph B D) (hπ : ∀ i, 0 < π i) (h : Flow B π R K)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ)
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i x, lap B π (e i) x = d i * e i x)
    (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (hs : ∀ j, t (j+1) = 2 * t j) (n : ℕ)
    (g : ℕ → V → ℝ) :
    energy D (synthesis K t n g) ≤ 4 * (∑ i, π i * (∑ j ∈ Finset.range n, (g j i)^2)) := by
  let H := rootMap e d
  let A (j : ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) := (Matrix.of (K (t j))).mulVecLin
  let M (j : ℕ) := Real.sqrt (t j) • H.comp (A j)
  have hm (j : ℕ) (i : V) : M j (e i) = multiplier (t j) (d i) • e i := by
    have ha : A j (e i) = ((1 + t j * d i)^2)⁻¹ • e i :=
      eigenK h (e i) (d i) (hd i) (he i) (t j) (ht j)
    unfold M
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ha,
      map_smul, show H (e i) = _ from rootMap_apply e d i, smul_smul, smul_smul, mul_assoc]
    rfl
  have hH := root_operator h hG.bsymm hπ e d hd he
  have hb := Frame.bound hπ hH hd n M (fun j => multiplier (t j)) hm
    (fun i => multiplier_sum t ht hs n (hd i)) g
  have hz : H (synthesis K t n g) = ∑ j ∈ Finset.range n, M j (g j) := by
    have hc : synthesis K t n g = ∑ j ∈ Finset.range n, Real.sqrt (t j) • A j (g j) := by
      funext i
      rw [Finset.sum_apply]
      rfl
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  dsimp only at hb
  rw [← hz] at hb
  have hq : (∑ j ∈ Finset.range n, obsPair π (g j) (g j)) =
      ∑ i, π i * (∑ j ∈ Finset.range n, (g j i)^2) := by
    unfold obsPair
    rw [Finset.sum_comm]
    simp only [sq, mul_assoc, Finset.mul_sum]
  rw [hq, show obsPair π (H (synthesis K t n g)) (H (synthesis K t n g)) =
    ∑ i, π i * (H (synthesis K t n g) i)^2 by simp only [obsPair, sq, mul_assoc]] at hb
  refine (hG.dom _).trans ?_
  rw [hH.square]
  change 2 * (∑ i, π i * (H (synthesis K t n g) i)^2) ≤ _
  linarith only [hb]

end Lewis.Bridge
