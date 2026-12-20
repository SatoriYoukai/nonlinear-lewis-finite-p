import Embed.Defs

/-! Signed separating functionals and nonnegative symmetric edge weights.
Symmetrization doubles both sides of the comparison because we use ordered
pairs. Zero diagonal entries are enforced before applying the comparison. -/

noncomputable section
namespace Lewis.Bridge

variable {V : Type}

section
variable [DecidableEq V]

private def pairedPositive (w : V × V → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else max (w (i,j)) 0 + max (w (j,i)) 0

private theorem paired_nn (w : V × V → ℝ) (i j : V) : 0 ≤ pairedPositive w i j := by
  unfold pairedPositive
  split
  · exact le_rfl
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem paired_symm (w : V × V → ℝ) (i j : V) :
    pairedPositive w i j = pairedPositive w j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [pairedPositive, if_neg h, if_neg (Ne.symm h), add_comm]

private theorem paired_zero (w : V × V → ℝ) (i : V) : pairedPositive w i i = 0 := by
  simp [pairedPositive]

variable [Fintype V]

private theorem paired_sum (w : V × V → ℝ) (G : V → V → ℝ)
    (hs : ∀ i j, G i j = G j i) (hz : ∀ i, G i i = 0) :
    (∑ i, ∑ j, pairedPositive w i j * G i j) =
      2 * ∑ e : V × V, max (w e) 0 * G e.1 e.2 := by
  let P : V → V → ℝ := fun i j => max (w (i,j)) 0 * G i j
  calc
    _ = ∑ i, ∑ j, (P i j + P j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [P, hz]
      · unfold P pairedPositive
        rw [if_neg h, add_mul, hs j i]
    _ = 2 * ∑ i, ∑ j, P i j := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => P j i), two_mul]
    _ = _ := by simp only [Fintype.sum_prod_type, P]

private theorem paired_energy (w : V × V → ℝ) (f : V → ℝ) :
    energy (pairedPositive w) f =
      2 * ∑ e : V × V, max (w e) 0 * (f e.1 - f e.2) ^ 2 := by
  exact paired_sum w (fun i j => (f i - f j) ^ 2)
    (fun i j => by ring) (fun i => by simp)

private theorem paired_dominates (w : V × V → ℝ)
    (hw : ∀ f : V → ℝ, 0 ≤ ∑ e : V × V, w e * (f e.1 - f e.2) ^ 2) :
    Dominates (pairedPositive w) (pairedPositive (-w)) := by
  intro f
  rw [paired_energy, paired_energy]
  refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) (by norm_num)
  rw [← Finset.sum_sub_distrib]
  refine (hw f).trans_eq (Finset.sum_congr rfl fun e _ => ?_)
  rw [← sub_mul, Pi.neg_apply]
  rcases le_total 0 (w e) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private theorem paired_mass (w : V × V → ℝ) {d : V → V → ℝ}
    (hs : ∀ i j, d i j = d j i) (hz : ∀ i, d i i = 0) :
    mass (pairedPositive w) d =
      2 * ∑ e : V × V, max (w e) 0 * d e.1 e.2 ^ 2 := by
  exact paired_sum w (fun i j => d i j ^ 2)
    (fun i j => by rw [hs i j]) (fun i => by simp [hz])

end

private def interiorPoint (C : ℝ) (d : V → V → ℝ) (w : V × V → ℝ) (e : V × V) : ℝ :=
  (if 0 ≤ w e then 2 * C + 2 else 2) * d e.1 e.2 ^ 2

private theorem interior_sum [Fintype V] (C : ℝ) (d : V → V → ℝ) (w : V × V → ℝ) :
    (∑ e, w e * interiorPoint C d w e) =
      (2 * C + 2) * (∑ e : V × V, max (w e) 0 * d e.1 e.2 ^ 2) -
        2 * (∑ e : V × V, max ((-w) e) 0 * d e.1 e.2 ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold interiorPoint
  rw [Pi.neg_apply]
  by_cases h : 0 ≤ w e
  · rw [if_pos h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · have hn := (not_le.mp h).le
    rw [if_neg h, max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    ring

/-- A functional nonnegative on every squared scalar difference cannot
be strictly negative throughout the open target box. -/
theorem signed_box [Fintype V] (d : V → V → ℝ) {C : ℝ} (hC : 0 < C)
    (hp : ∀ i j, i ≠ j → 0 < d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (hd : Compares d C) (w : V × V → ℝ)
    (hw : ∀ f : V → ℝ, 0 ≤ ∑ e : V × V, w e * (f e.1 - f e.2) ^ 2) :
    ∃ x ∈ openBox d C, 0 ≤ ∑ e, w e * x e := by
  classical
  refine ⟨interiorPoint C d w, ?_, ?_⟩
  · intro i j hij
    have hpos : 0 < d i j ^ 2 := pow_pos (hp i j hij) _
    have hl : (1 : ℝ) < (if 0 ≤ w (i,j) then 2 * C + 2 else 2) := by
      split <;> linarith
    have hu : (if 0 ≤ w (i,j) then 2 * C + 2 else 2) < 2 * C + 3 := by
      split <;> linarith
    exact ⟨lt_mul_of_one_lt_left hpos hl, mul_lt_mul_of_pos_right hu hpos⟩
  · have h := hd (pairedPositive w) (pairedPositive (-w))
      (paired_nn w) (paired_symm w) (paired_zero w)
      (paired_nn (-w)) (paired_symm (-w)) (paired_zero (-w)) (paired_dominates w hw)
    rw [paired_mass (-w) hs hz, paired_mass w hs hz] at h
    have hn : 0 ≤ ∑ e : V × V, max (w e) 0 * d e.1 e.2 ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)
    rw [interior_sum]
    linarith only [h, hn]

end Lewis.Bridge

