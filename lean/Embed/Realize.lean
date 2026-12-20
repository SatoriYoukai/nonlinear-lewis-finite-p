import Embed.Euclidean
import Embed.Separate

/-! Polarization is unnecessary for an open distance box. Each element
of the cone comes with a finite family of real coordinates. -/

noncomputable section
namespace Lewis.Bridge

theorem realize {V : Type} [Fintype V] (d : V → V → ℝ) {C L : ℝ}
    (hC : 0 < C) (hL : 1 ≤ L) (hCL : 2*C+3 ≤ L^2)
    (hp : ∀ i j, i ≠ j → 0 < d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (hd : Compares d C) :
    ∃ J : V → HilbertTarget, ∀ i j, d i j ≤ dist (J i) (J j) ∧
      dist (J i) (J j) ≤ L * d i j := by
  obtain ⟨x, ⟨W, hW, F, hF⟩, hx⟩ := separate d hC hp hs hz hd
  let _ : Fintype W := hW
  obtain ⟨G, hG⟩ := euclidean W
  let J (i : V) := G (fun k => F k i)
  have he (i j : V) : dist (J i) (J j)^2 = x (i,j) := by
    simp only [J, hG, hF i j, Real.rpow_two, sq_abs]
  refine ⟨J, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp [hz]
  have hdij := (hp i j hij).le
  have hl := zero_le_one.trans hL
  have h := hx i j hij
  rw [← he] at h
  refine ⟨(sq_le_sq₀ hdij dist_nonneg).mp h.1.le,
    (sq_le_sq₀ dist_nonneg (mul_nonneg hl hdij)).mp ?_⟩
  rw [mul_pow]
  exact h.2.le.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg _))

end Lewis.Bridge
