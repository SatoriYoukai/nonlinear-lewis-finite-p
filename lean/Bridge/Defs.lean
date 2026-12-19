import Lewis

/-! Ordered-pair notation for the finite vector-valued comparison. -/

noncomputable section
namespace Lewis.Bridge

variable {V W : Type*} [Fintype V] [Fintype W]

def vert (π : V → ℝ) (p : ℝ) (f : V → ℝ) : ℝ := ∑ i, π i * |f i| ^ p

def edge (B σ : V → V → ℝ) (p : ℝ) (f : V → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * σ i j ^ 2 * |(f i - f j) / σ i j| ^ p

def mass (B d : V → V → ℝ) : ℝ := ∑ i, ∑ j, B i j * d i j ^ 2

def moments (B σ d : V → V → ℝ) (p : ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * σ i j ^ 2 * (d i j / σ i j) ^ p

def distP (p : ℝ) (F : W → V → ℝ) (i j : V) : ℝ :=
  (∑ k, |F k i - F k j| ^ p) ^ (1 / p)

def Valid (B σ : V → V → ℝ) : Prop := ∀ i j, 0 < B i j → 0 < σ i j

def Forward (B σ : V → V → ℝ) (π : V → ℝ)
    (H : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (p C : ℝ) : Prop :=
  ∀ f, edge B σ p f ≤ C * vert π p (H f)

def Reverse (B σ : V → V → ℝ) (π : V → ℝ)
    (H : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (p C : ℝ) : Prop :=
  ∀ f, vert π p (H f) ≤ C * edge B σ p f

def dualCost (p q C : ℝ) : ℝ := (2 * (C ^ (1 / q))) ^ p

end Lewis.Bridge
