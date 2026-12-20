import Embed

/-! Finite coordinate witnesses for lower bounds. -/

noncomputable section
namespace Lewis.Bridge

def vec {W : Type} [Fintype W] (p : ℝ) (x y : W → ℝ) : ℝ :=
  (∑ i, |x i - y i| ^ p) ^ (1 / p)

def Hard (p : ℝ) (n : ℕ) (D : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (s : Finset (W → ℝ)), 2 ≤ s.card ∧ s.card ≤ n ∧
    ∀ (J : (W → ℝ) → HilbertTarget) (L : ℝ), 1 ≤ L →
      (∀ x ∈ s, ∀ y ∈ s, vec p x y ≤ dist (J x) (J y) ∧
        dist (J x) (J y) ≤ L * vec p x y) → D ≤ L

theorem quad (a b c d : HilbertTarget) :
    dist a b ^ 2 + dist c d ^ 2 ≤
    dist a c ^ 2 + dist c b ^ 2 + dist b d ^ 2 + dist d a ^ 2 := by
  have h := sq_nonneg ‖(a+b)-(c+d)‖
  simp only [dist_eq_norm, norm_sub_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
    real_inner_comm a d, real_inner_comm b c] at h ⊢
  linarith only [h]

theorem vec_nn {W : Type} [Fintype W] (p : ℝ) (x y : W → ℝ) : 0 ≤ vec p x y :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

end Lewis.Bridge
