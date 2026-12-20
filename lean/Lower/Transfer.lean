import Lower.Isometry
import Lower.Bounded

/-! Transfer a finite-coordinate witness to the exact function space. -/

noncomputable section
namespace Lewis.Bridge

private theorem vec_pos {W : Type} [Fintype W] (p : ℝ) {x y : W → ℝ} (h : x ≠ y) :
    0 < vec p x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold vec
  refine Real.rpow_pos_of_pos ?_ _
  refine Finset.sum_pos' (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  exact ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hi)) _⟩

theorem hard_le {p D : ℝ} (hp : 1 ≤ p) {m n : ℕ} (h : Hard p m D) (hm : m ≤ n) :
    D ≤ c₂n p n := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  obtain ⟨W, hW, s, hs, hs', htest⟩ := h
  let _ : Fintype W := hW
  obtain ⟨F, hF⟩ := finite_lp hp W
  have hi : Function.Injective F := by
    intro x y hxy
    by_contra hne
    have hv := vec_pos p hne
    rw [← hF, hxy, dist_self] at hv
    exact lt_irrefl _ hv
  let t := s.image F
  have ht : t.card = s.card := Finset.card_image_of_injective _ hi
  apply witness_le hp t (hs.trans ht.ge) (ht.le.trans (hs'.trans hm))
  rintro L ⟨hL, J, hJ⟩
  let G (x : W → ℝ) : HilbertTarget := if hx : F x ∈ t then J ⟨F x, hx⟩ else 0
  apply htest G L hL
  intro x hx y hy
  have hx' : F x ∈ t := Finset.mem_image_of_mem F hx
  have hy' : F y ∈ t := Finset.mem_image_of_mem F hy
  simpa only [G, dif_pos hx', dif_pos hy', hF] using hJ ⟨F x, hx'⟩ ⟨F y, hy'⟩

end Lewis.Bridge
