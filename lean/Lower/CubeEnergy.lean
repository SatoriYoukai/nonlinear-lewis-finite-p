import Lower.Defs

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

abbrev BoolCube (k : ℕ) := Fin k → Bool

def cubeOpp {k : ℕ} (x : BoolCube k) : BoolCube k := fun i => !x i

def cubeFlip {k : ℕ} (x : BoolCube k) (i : Fin k) : BoolCube k :=
  fun j => if j = i then !x j else x j

private theorem cubeOpp_cons {k : ℕ} (b : Bool) (x : BoolCube k) :
    cubeOpp (Fin.cons b x) = Fin.cons (!b) (cubeOpp x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cubeOpp]
  · simp [cubeOpp]

private theorem cubeFlip_cons_zero {k : ℕ} (b : Bool) (x : BoolCube k) :
    cubeFlip (Fin.cons b x) 0 = Fin.cons (!b) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cubeFlip]
  · simp [cubeFlip]

private theorem cubeFlip_cons_succ {k : ℕ} (b : Bool) (x : BoolCube k) (j : Fin k) :
    cubeFlip (Fin.cons b x) j.succ = Fin.cons b (cubeFlip x j) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [cubeFlip, Ne.symm (Fin.succ_ne_zero j)]
  · simp [cubeFlip]

private theorem cube_sum_cons {k : ℕ} (F : BoolCube (k + 1) → ℝ) :
    (∑ z, F z) = ∑ b : Bool, ∑ x : BoolCube k, F (Fin.cons b x) := by
  have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool))
    (fun z => F (Fin.cons z.1 z.2)) F (fun _ => rfl)
  rw [Fintype.sum_prod_type] at he
  exact he.symm

theorem cube_card (k : ℕ) : Fintype.card (BoolCube k) = 2^k := by
  simp [BoolCube]

/-- A uniform bound on squared edge lengths controls the sum of squared antipodal lengths. -/
theorem cube_antipodal_sum (k : ℕ) (f : BoolCube k → HilbertTarget) (M : ℝ)
    (h : ∀ x i, dist (f x) (f (cubeFlip x i))^2 ≤ M) :
    (∑ x, dist (f x) (f (cubeOpp x))^2) ≤ (2 : ℝ)^k * (k : ℝ) * M := by
  induction k with
  | zero =>
    have hop (x : BoolCube 0) : cubeOpp x = x := Subsingleton.elim _ _
    simp [hop]
  | succ k ih =>
    let lo (x : BoolCube k) := f (Fin.cons false x)
    let hi (x : BoolCube k) := f (Fin.cons true x)
    have hlo := ih lo (fun x i => by simpa only [lo, cubeFlip_cons_succ] using h (Fin.cons false x) i.succ)
    have hhi := ih hi (fun x i => by simpa only [hi, cubeFlip_cons_succ] using h (Fin.cons true x) i.succ)
    calc
      _ = ∑ x : BoolCube k,
          (dist (lo x) (hi (cubeOpp x))^2 + dist (hi x) (lo (cubeOpp x))^2) := by
        rw [cube_sum_cons, Fintype.sum_bool, Finset.sum_add_distrib]
        simp [cubeOpp_cons, lo, hi, add_comm]
      _ ≤ ∑ x : BoolCube k,
          (dist (lo x) (lo (cubeOpp x))^2 + dist (hi x) (hi (cubeOpp x))^2 + (M + M)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h₀ : dist (lo x) (hi x)^2 ≤ M := by
          simpa [lo, hi, cubeFlip_cons_zero] using h (Fin.cons false x) 0
        have h₁ : dist (lo (cubeOpp x)) (hi (cubeOpp x))^2 ≤ M := by
          simpa [lo, hi, cubeFlip_cons_zero] using h (Fin.cons false (cubeOpp x)) 0
        have hq := quad (lo x) (hi (cubeOpp x)) (lo (cubeOpp x)) (hi x)
        rw [dist_comm (lo (cubeOpp x)) (hi x), dist_comm (hi (cubeOpp x)) (hi x),
          dist_comm (hi x) (lo x)] at hq
        linarith only [hq, h₀, h₁]
      _ = (∑ x : BoolCube k, dist (lo x) (lo (cubeOpp x))^2) +
          (∑ x : BoolCube k, dist (hi x) (hi (cubeOpp x))^2) + (2 : ℝ)^k * (M + M) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, cube_card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]
      _ ≤ ((2 : ℝ)^k * (k : ℝ) * M) + ((2 : ℝ)^k * (k : ℝ) * M) + (2 : ℝ)^k * (M + M) :=
        add_le_add (add_le_add hlo hhi) le_rfl
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

end Lewis.Bridge
