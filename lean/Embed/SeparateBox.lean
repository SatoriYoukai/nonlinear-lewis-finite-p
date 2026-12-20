import Embed.Defs

/-! The diagonal coordinates are free. The remaining constraints are a
finite family of open interval tests on continuous coordinate maps. -/

noncomputable section
namespace Lewis.Bridge

variable {V : Type}

theorem openBox_convex (d : V → V → ℝ) (C : ℝ) : Convex ℝ (openBox d C) := by
  intro x hx y hy a b ha hb hab i j hij
  have hI : Convex ℝ (Set.Ioo (d i j ^ 2) ((2*C+3) * d i j ^ 2)) := convex_Ioo _ _
  exact hI (x := x (i,j)) (hx i j hij) (y := y (i,j)) (hy i j hij) ha hb hab

theorem openBox_open [Fintype V] (d : V → V → ℝ) (C : ℝ) : IsOpen (openBox d C) := by
  have he : openBox d C = ⋂ i, ⋂ j, {x : V × V → ℝ |
      i ≠ j → d i j ^ 2 < x (i,j) ∧ x (i,j) < (2*C+3) * d i j ^ 2} := by
    ext x
    simp only [openBox, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_implies]
    exact isOpen_Ioo.preimage (continuous_apply (i,j))

theorem scalar_square_mem (f : V → ℝ) :
    (fun e : V × V => (f e.1 - f e.2)^2) ∈ momentsCone V 2 := by
  refine ⟨Unit, inferInstance, fun _ => f, ?_⟩
  intro i j
  simp

end Lewis.Bridge
