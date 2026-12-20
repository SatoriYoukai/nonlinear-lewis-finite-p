import Mathlib

/-! An open convex target and a cone in a finite coordinate space. No
closedness of the cone is needed for this version of the alternative. -/

noncomputable section
namespace Lewis.Bridge

variable {ι : Type*} [Fintype ι]

private theorem sep_coefficients (f : StrongDual ℝ (ι → ℝ)) :
    ∃ w : ι → ℝ, ∀ x : ι → ℝ, f x = ∑ i, w i * x i := by
  classical
  let e (i j : ι) : ℝ := if i = j then 1 else 0
  refine ⟨fun i => f (e i), fun x => ?_⟩
  have hx : x = ∑ i, x i • e i := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  calc
    f x = f (∑ i, x i • e i) := congrArg f hx
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]

theorem finite_open_cone {S T : Set (ι → ℝ)}
    (hc : Convex ℝ S) (ho : IsOpen S) (ht : Convex ℝ T) (hz : 0 ∈ T)
    (hm : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ T, c • x ∈ T)
    (hw : ∀ w : ι → ℝ, (∀ x ∈ T, 0 ≤ ∑ i, w i * x i) → ∃ x ∈ S, 0 ≤ ∑ i, w i * x i) :
    ∃ x ∈ T, x ∈ S := by
  by_contra h
  have hd : Disjoint S T := Set.disjoint_left.mpr fun x hx hy => h ⟨x, hy, hx⟩
  obtain ⟨f, u, hS, hT⟩ := geometric_hahn_banach_open hc ho ht hd
  have hu : u ≤ 0 := by simpa only [map_zero] using hT 0 hz
  obtain ⟨w, hw'⟩ := sep_coefficients f
  have hn (x : ι → ℝ) (hx : x ∈ T) : 0 ≤ ∑ i, w i * x i := by
    rw [← hw']
    by_contra! hneg
    have hpos : 0 < (u - 1) / f x := div_pos_of_neg_of_neg (by linarith) hneg
    have ht' := hT _ (hm _ hpos.le x hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at ht'
    linarith
  obtain ⟨x, hx, hp⟩ := hw w hn
  rw [← hw'] at hp
  exact (not_lt_of_ge hp) ((hS x hx).trans_le hu)

end Lewis.Bridge
