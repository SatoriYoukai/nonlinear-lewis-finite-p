import Lewis.EigenRow
import Lewis.SpectralIntegral
import Lewis.SpectralSquare

/-!
# The order property for the spectral square root

Use t = s² in the resolvent formula. The scalar multiplier is then
a / (1 + s² a), whose integral is (π/2) √a even when a = 0.
-/

noncomputable section
open MeasureTheory Set

namespace Lewis

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

private def pairLin (π a : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun := obsPair π a
  map_add' := by
    intro f g
    simp only [obsPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [obsPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private def rowLin (P : V → V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := rowMap P
  map_add' := by
    intro f g
    funext i
    simp only [rowMap, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    funext i
    simp only [rowMap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem expand_pair (e : Module.Basis V ℝ (V → ℝ))
    (F : (V → ℝ) →ₗ[ℝ] ℝ) (v : V → ℝ) :
    F v = ∑ k, (e.repr v) k * F (e k) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg F (e.sum_repr v)).symm

theorem integral_pair (h : Flow B π R K)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) (a b : V → ℝ) :
    (∫ s in Ioi (0 : ℝ), obsPair π a (b - rowMap (R (s^2)) b) / s^2) =
      (Real.pi / 2) * obsPair π a (rootMap e d b) := by
  let c (k : V) := (e.repr b) k * obsPair π a (e k)
  let f (k : V) (s : ℝ) := c k * (d k / (1 + s^2 * d k))
  have hf (k : V) : Integrable (f k) (volume.restrict (Ioi 0)) :=
    (spectral_integral (d k) (hd k)).1.integrable.const_mul _
  have eq : EqOn (fun s : ℝ => obsPair π a (b - rowMap (R (s^2)) b) / s^2)
      (fun s => ∑ k, f k s) (Ioi 0) := by
    intro s hs
    have hp : 0 < s := hs
    let F := (pairLin π a).comp (LinearMap.id - rowLin (R (s^2)))
    change F b / s^2 = ∑ k, f k s
    rw [expand_pair e F, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (e.repr b) k * pairLin π a (e k - rowMap (R (s^2)) (e k)) / s^2 = _
    rw [eigen_row h (e k) (d k) (hd k) (he k) s hp, map_smul, smul_eq_mul]
    change _ * (_ * obsPair π a (e k)) / s^2 = _
    unfold f c
    have hn : s ≠ 0 := hp.ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_finsetSum _ (f := f)
    (fun k _ => hf k)]
  let G := (pairLin π a).comp (rootMap e d)
  change _ = _ * G b
  rw [expand_pair e G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold f
  rw [integral_const_mul, (spectral_integral _ (hd k)).2]
  change _ = _ * (_ * pairLin π a (rootMap e d (e k)))
  rw [rootMap_apply, map_smul, smul_eq_mul]
  change _ = _ * (_ * (_ * obsPair π a (e k)))
  unfold c
  ring

theorem root_operator (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) :
    ObstacleOperator B π (rootMap e d) := by
  have hp : 0 < Real.pi / 2 := by positivity
  have hsymm (a b : V → ℝ) : obsPair π a (rootMap e d b) = obsPair π b (rootMap e d a) := by
    apply mul_left_cancel₀ hp.ne'
    rw [← integral_pair h e d hd he, ← integral_pair h e d hd he]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs' => ?_
    have hp' : 0 < s := hs'
    exact congrArg (fun x => x / s^2) (diff_symm h hs hπ a b (pow_pos hp' 2))
  refine ⟨hsymm, ?_, rootMap_square e d hd he hs hπ hsymm⟩
  intro a b hab
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_zero, ← integral_pair h e d hd he]
  refine setIntegral_nonneg measurableSet_Ioi fun s hs' => ?_
  have hp' : 0 < s := hs'
  exact div_nonneg (diff_ordered h hs hπ a b hab (pow_pos hp' 2)) (sq_nonneg _)

end Lewis
