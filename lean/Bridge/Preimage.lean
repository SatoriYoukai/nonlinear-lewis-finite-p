import Bridge.Defs

/-! Polarization and solvability on the weighted mean-zero subspace. -/

noncomputable section

namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
  {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)}

theorem polar (hH : ObstacleOperator B π H) (f g : V → ℝ) :
    2 * obsPair π (H f) (H g) =
      ∑ i, ∑ j, B i j * (f i - f j) * (g i - g j) := by
  have he : energy B (f + g) = energy B f + energy B g +
      2 * (∑ i, ∑ j, B i j * (f i - f j) * (g i - g j)) := by
    simp only [energy, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hv : (∑ i, π i * (H (f + g) i)^2) =
      (∑ i, π i * (H f i)^2) + (∑ i, π i * (H g i)^2) + 2 * obsPair π (H f) (H g) := by
    simp only [map_add, Pi.add_apply, obsPair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hH.square, hH.square, hH.square, hv] at he
  linarith only [he]

theorem orthogonal_const (hH : ObstacleOperator B π H) (hπ : ∀ i, 0 < π i) (f : V → ℝ) :
    (∑ i, π i * H f i) = 0 := by
  have hz : (∑ i, π i * (H (1 : V → ℝ) i)^2) = 0 := by
    have he := hH.square (1 : V → ℝ)
    rw [show energy B (1 : V → ℝ) = 0 by simp [energy]] at he
    linarith only [he]
  have hone : H (1 : V → ℝ) = 0 := by
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hπ j).le (sq_nonneg (H (1 : V → ℝ) j)))).mp hz i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hπ i).ne')
  simpa [obsPair, hone] using hH.symm (1 : V → ℝ) f

private theorem kernel_const (hH : ObstacleOperator B π H) (hb : ∀ i j, 0 ≤ B i j)
    (hb' : ∀ i j, i ≠ j → 0 < B i j) (f : V → ℝ) (hf : H f = 0) (i j : V) :
    f i = f j := by
  by_cases hij : i = j
  · rw [hij]
  have he : energy B f = 0 := by rw [hH.square, hf]; simp
  unfold energy at he
  have hn (a b : V) := mul_nonneg (hb a b) (sq_nonneg (f a - f b))
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b))).mp he i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn i b)).mp hi j (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hj).resolve_left (hb' i j hij).ne'))

/-- Add the unnormalized weighted sum as a constant function. -/
private def corrected (π : V → ℝ) (H : (V → ℝ) →ₗ[ℝ] (V → ℝ)) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := H f i + ∑ j, π j * f j
  map_add' f g := by
    funext i
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r f := by
    funext i
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private theorem sum_corrected (hH : ObstacleOperator B π H) (hπ : ∀ i, 0 < π i) (f : V → ℝ) :
    (∑ i, π i * corrected π H f i) = (∑ i, π i) * (∑ i, π i * f i) := by
  change (∑ i, π i * (H f i + ∑ j, π j * f j)) = _
  simp only [mul_add, Finset.sum_add_distrib, orthogonal_const hH hπ, zero_add,
    ← Finset.sum_mul]

theorem centered_preimage [Nonempty V] (hH : ObstacleOperator B π H) (hb : ∀ i j, 0 ≤ B i j)
    (hb' : ∀ i j, i ≠ j → 0 < B i j) (hπ : ∀ i, 0 < π i) (v : V → ℝ) :
    ∃ g : V → ℝ, ∀ i, H g i = v i - (∑ j, π j * v j) / (∑ j, π j) := by
  have hm : (∑ i, π i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => hπ i) Finset.univ_nonempty).ne'
  have hinj : Function.Injective (corrected π H) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have hz : (∑ i, π i) * (∑ i, π i * f i) = 0 := by
      rw [← sum_corrected hH hπ, hf]
      simp
    have hmz := (mul_eq_zero.mp hz).resolve_left hm
    have hk : H f = 0 := by
      funext i
      have hi := congrFun hf i
      change H f i + (∑ j, π j * f j) = 0 at hi
      simpa only [hmz, add_zero, Pi.zero_apply] using hi
    funext i
    have he : (∑ j, π j) * f i = 0 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_congr rfl fun j _ =>
        congrArg (π j * ·) (kernel_const hH hb hb' f hk i j)).trans hmz
    exact (mul_eq_zero.mp he).resolve_left hm
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective hinj v
  have he := sum_corrected hH hπ g
  rw [hg] at he
  refine ⟨g, fun i => ?_⟩
  rw [he, mul_div_cancel_left₀ _ hm, eq_sub_iff_add_eq]
  exact congrFun hg i

end Lewis.Bridge
