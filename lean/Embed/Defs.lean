import Scalar

/-! Distances in real Lp and the finite-dimensional moment cone. -/

open MeasureTheory Set
noncomputable section
namespace Lewis.Bridge

def unitMass : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

abbrev RealLp (p : ℝ) := Lp ℝ (ENNReal.ofReal p) unitMass
abbrev HilbertTarget := Lp ℝ 2 unitMass

def momentsCone (V : Type) (p : ℝ) : Set (V × V → ℝ) :=
  {x | ∃ (W : Type) (_ : Fintype W) (F : W → V → ℝ),
    ∀ i j, x (i, j) = ∑ k, |F k i - F k j| ^ p}

def Compares {V : Type} [Fintype V] (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∀ B D : V → V → ℝ, (∀ i j, 0 ≤ B i j) → (∀ i j, B i j = B j i) →
    (∀ i, B i i = 0) → (∀ i j, 0 ≤ D i j) → (∀ i j, D i j = D j i) →
    (∀ i, D i i = 0) → Dominates B D → mass D d ≤ C * mass B d

def openBox {V : Type} (d : V → V → ℝ) (C : ℝ) : Set (V × V → ℝ) :=
  {x | ∀ i j, i ≠ j → d i j ^ 2 < x (i,j) ∧ x (i,j) < (2*C+3) * d i j ^ 2}

end Lewis.Bridge
