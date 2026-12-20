import Lower.RatePower
import Lower.Diamond

/-! Start the iterated quadrilateral on a unit edge. The `some` coordinates
are reserved for the k successive subdivisions along each branch. -/

noncomputable section
namespace Lewis.Bridge

theorem diamond {p : ℝ} (hp : 2 < p) (k : ℕ) (hk : 0 < k) :
    Hard p (2 * 4 ^ k) (Real.exp (-1 / p) * (k : ℝ) ^ |1 / 2 - 1 / p|) := by
  classical
  let a : Option (Fin k) → ℝ := fun _ => 0
  let b : Option (Fin k) → ℝ := fun i => if i = none then 1 else 0
  let S : Finset (Option (Fin k)) := Finset.univ.image some
  let δ := (k : ℝ) ^ (-1 / p)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk0 _
  have hab : a ≠ b := by
    intro h
    have he := congrFun h none
    simp [a, b] at he
  have hS : k ≤ S.card := by
    unfold S
    rw [Finset.card_image_of_injective _ (Option.some_injective (Fin k))]
    simp
  have he (i) (hi : i ∈ S) : a i = b i := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simp [a, b]
  have hv : vec p a b = 1 := by
    unfold vec
    rw [Finset.sum_eq_single none]
    · simp [a, b]
    · intro i _ hi
      simp [a, b, hi, Real.zero_rpow (show p ≠ 0 by linarith)]
    · simp
  obtain ⟨s, ha, hb, hcard, hrec⟩ := diamond_aux hp hδ k a b S hS he
  have hs : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  refine ⟨Option (Fin k), inferInstance, s, hs, hcard, ?_⟩
  intro J L hL hJ
  have h := hrec J L hL hJ
  rw [hv, one_pow, mul_one, mul_one] at h
  exact diamond_rate hp hk hL ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

end Lewis.Bridge

