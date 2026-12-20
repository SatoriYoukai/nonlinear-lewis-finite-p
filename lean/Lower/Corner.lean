import Lower.Defs

/-! One quadrilateral in the iterated construction for the lower bound. -/

namespace Lewis.Bridge

variable {W : Type} [Fintype W] {p δ : ℝ}

theorem vec_symm (p : ℝ) (a b : W → ℝ) : vec p a b = vec p b a := by
  unfold vec
  simp only [abs_sub_comm (a _) (b _)]

/-- In a fresh coordinate the new displacement is independent of the
old coordinate differences. The formula includes coincident old endpoints. -/
private theorem corner_leg (hp : 2 < p) (hδ : 0 < δ)
    (a b z : W → ℝ) (i : W) (hi : a i = b i)
    (hzi : |a i - z i| = δ * (vec p a b / 2))
    (hz : ∀ j, j ≠ i → z j = (a j + b j) / 2) :
    vec p a z ^ 2 = (1 + δ ^ p) ^ (2 / p) * (vec p a b) ^ 2 / 4 := by
  classical
  have hp0 : 0 < p := by linarith
  have hl := vec_nn p a b
  have hv : (∑ j, |a j - b j| ^ p) = vec p a b ^ p := by
    unfold vec
    rw [one_div, Real.rpow_inv_rpow
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hp0.ne']
  have hj (j : W) : |a j - z j| ^ p = |a j - b j| ^ p / (2 : ℝ) ^ p +
      (if j = i then (δ * (vec p a b / 2)) ^ p else 0) := by
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, hzi, hi, sub_self, abs_zero, Real.zero_rpow hp0.ne', zero_div, zero_add]
    · rw [if_neg hji, add_zero, hz j hji,
        show a j - (a j + b j) / 2 = (a j - b j) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.div_rpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : (∑ j, |a j - z j| ^ p) =
      (1 + δ ^ p) * (vec p a b / 2) ^ p := by
    simp only [hj, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [hv, Real.mul_rpow hδ.le (by positivity : 0 ≤ vec p a b / 2),
      Real.div_rpow hl (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hbase : 0 ≤ 1 + δ ^ p := by positivity
  have hhalf : 0 ≤ vec p a b / 2 := by positivity
  change ((∑ j, |a j - z j| ^ p) ^ (1 / p)) ^ 2 = _
  rw [hs, Real.mul_rpow hbase (Real.rpow_nonneg hhalf p), one_div,
    Real.rpow_rpow_inv hhalf hp0.ne', mul_pow, ← Real.rpow_mul_natCast hbase,
    show p⁻¹ * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]
  ring

/-- Place two new points on opposite sides of the midpoint in coordinate i.
Every other coordinate shared by the old endpoints is preserved. -/
theorem corner (hp : 2 < p) (hδ : 0 < δ) (a b : W → ℝ) (i : W) (hi : a i = b i) :
    ∃ c d : W → ℝ,
      vec p a c ^ 2 = (1 + δ ^ p) ^ (2 / p) * (vec p a b) ^ 2 / 4 ∧
      vec p a d ^ 2 = (1 + δ ^ p) ^ (2 / p) * (vec p a b) ^ 2 / 4 ∧
      vec p b c ^ 2 = (1 + δ ^ p) ^ (2 / p) * (vec p a b) ^ 2 / 4 ∧
      vec p b d ^ 2 = (1 + δ ^ p) ^ (2 / p) * (vec p a b) ^ 2 / 4 ∧
      vec p c d ^ 2 = δ ^ 2 * (vec p a b) ^ 2 ∧
      (∀ j, j ≠ i → a j = b j → a j = c j ∧ a j = d j) := by
  classical
  have hp0 : 0 < p := by linarith
  have hl := vec_nn p a b
  let u := δ * (vec p a b / 2)
  have hu : 0 ≤ u := by unfold u; positivity
  let c (j : W) := if j = i then a i + u else (a j + b j) / 2
  let d (j : W) := if j = i then a i - u else (a j + b j) / 2
  have hci : |a i - c i| = u := by
    unfold c
    rw [if_pos rfl, show a i - (a i + u) = -u by ring, abs_neg, abs_of_nonneg hu]
  have hdi : |a i - d i| = u := by
    unfold d
    rw [if_pos rfl, sub_sub_cancel, abs_of_nonneg hu]
  have hc (j : W) (hj : j ≠ i) : c j = (a j + b j) / 2 := if_neg hj
  have hd (j : W) (hj : j ≠ i) : d j = (a j + b j) / 2 := if_neg hj
  refine ⟨c, d, corner_leg hp hδ a b c i hi hci hc,
    corner_leg hp hδ a b d i hi hdi hd, ?_, ?_, ?_, ?_⟩
  · rw [← vec_symm p b a]
    apply corner_leg hp hδ b a c i hi.symm
    · rw [← hi, vec_symm p b a]
      exact hci
    · intro j hj
      rw [hc j hj, add_comm]
  · rw [← vec_symm p b a]
    apply corner_leg hp hδ b a d i hi.symm
    · rw [← hi, vec_symm p b a]
      exact hdi
    · intro j hj
      rw [hd j hj, add_comm]
  · have hj (j : W) : |c j - d j| ^ p =
        if j = i then (δ * vec p a b) ^ p else 0 := by
      by_cases hji : j = i
      · subst j
        have he : c i - d i = δ * vec p a b := by
          unfold c d u
          rw [if_pos rfl, if_pos rfl]
          ring
        rw [if_pos rfl, he, abs_of_nonneg (mul_nonneg hδ.le hl)]
      · rw [if_neg hji, hc j hji, hd j hji, sub_self, abs_zero, Real.zero_rpow hp0.ne']
    change ((∑ j, |c j - d j| ^ p) ^ (1 / p)) ^ 2 = _
    simp only [hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [one_div, Real.rpow_rpow_inv (mul_nonneg hδ.le hl) hp0.ne', mul_pow]
  · intro j hj he
    rw [hc j hj, hd j hj, he]
    constructor <;> ring

end Lewis.Bridge
