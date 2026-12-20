import Scalar.MaxAlgebra

/-! A finite Doob inequality proved by summing increments of the running maximum.
The weights need not be normalized. The conditional-expectation identity is
only used with functions of the observations up through the current index. -/

noncomputable section
namespace Lewis.Bridge

variable {Ω : Type*} {a b : ℝ}

private def runMax (Z : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k+1, ω => max |Z k ω| (runMax Z k ω)

private theorem runMax_nn (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : 0 ≤ runMax Z k ω := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (abs_nonneg _).trans (le_max_left _ _)

private theorem runMax_ge (Z : ℕ → Ω → ℝ) (n : ℕ) :
    ∀ k < n, ∀ ω, |Z k ω| ≤ runMax Z n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro k hk ω
    rw [runMax]
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
    · exact le_max_left _ _
    · exact (ih k h ω).trans (le_max_right _ _)

private theorem runMax_eq (Z : ℕ → Ω → ℝ) (k : ℕ) (ω ω' : Ω)
    (h : ∀ l < k, Z l ω = Z l ω') : runMax Z k ω = runMax Z k ω' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runMax, runMax, h k (Nat.lt_succ_self k), ih (fun l hl => h l (Nat.lt_succ_of_lt hl))]

private def signedStep (x d : ℝ) := if 0 ≤ x then d else -d

private theorem signedStep_eq (x d : ℝ) : x * signedStep x d = |x| * d := by
  by_cases hx : 0 ≤ x
  · simp [signedStep, hx, abs_of_nonneg hx]
  · simp [signedStep, hx, abs_of_neg (lt_of_not_ge hx)]

private theorem signedStep_le (x y d : ℝ) (hd : 0 ≤ d) :
    y * signedStep x d ≤ |y| * d := by
  unfold signedStep
  split
  · exact mul_le_mul_of_nonneg_right (le_abs_self _) hd
  · rw [mul_neg, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) hd

variable [Fintype Ω]

private theorem step_bound (hab : Real.HolderConjugate a b)
    (μ : Ω → ℝ) (Z : ℕ → Ω → ℝ) (X : Ω → ℝ) (k : ℕ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hm : ∀ F : Ω → ℝ, (∀ ω ω', (∀ l ≤ k, Z l ω = Z l ω') → F ω = F ω') →
      (∑ ω, μ ω * Z k ω * F ω) = ∑ ω, μ ω * X ω * F ω) :
    (∑ ω, μ ω * runMax Z (k+1) ω ^ a) - (∑ ω, μ ω * runMax Z k ω ^ a) ≤
    (∑ ω, μ ω * (b * |X ω|) * runMax Z (k+1) ω ^ (a - 1)) -
    (∑ ω, μ ω * (b * |X ω|) * runMax Z k ω ^ (a - 1)) := by
  let d (ω : Ω) := runMax Z (k+1) ω ^ (a - 1) - runMax Z k ω ^ (a - 1)
  have hd (ω : Ω) : 0 ≤ d ω :=
    sub_nonneg.mpr (Real.rpow_le_rpow (runMax_nn Z k ω) (le_max_right _ _) hab.sub_one_pos.le)
  let F (ω : Ω) := signedStep (Z k ω) (d ω)
  have hF : ∀ ω ω', (∀ l ≤ k, Z l ω = Z l ω') → F ω = F ω' := by
    intro ω ω' h
    unfold F d
    rw [h k le_rfl, runMax_eq Z (k+1) ω ω' (fun l hl => h l (Nat.le_of_lt_succ hl)),
      runMax_eq Z k ω ω' (fun l hl => h l hl.le)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    _ ≤ b * (∑ ω, μ ω * Z k ω * F ω) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have ht := mul_le_mul_of_nonneg_left
        (max_advance hab (abs_nonneg (Z k ω)) (runMax_nn Z k ω)) (hμ ω)
      change μ ω * (runMax Z (k+1) ω ^ a - runMax Z k ω ^ a) ≤
        μ ω * (b * |Z k ω| * d ω) at ht
      rw [mul_assoc (μ ω) (Z k ω), show Z k ω * F ω = _ from signedStep_eq (Z k ω) (d ω)]
      linarith only [ht]
    _ = b * (∑ ω, μ ω * X ω * F ω) := by rw [hm F hF]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      have ht := mul_le_mul_of_nonneg_left (signedStep_le (Z k ω) (X ω) (d ω) (hd ω))
        (mul_nonneg hab.symm.pos.le (hμ ω))
      unfold F d
      unfold d at ht
      linarith only [ht]

theorem max_doob (ha : 1 < a) (μ : Ω → ℝ) (Z : ℕ → Ω → ℝ) (X : Ω → ℝ) (n : ℕ)
    (hμ : ∀ ω, 0 ≤ μ ω)
    (hm : ∀ k < n, ∀ F : Ω → ℝ, (∀ ω ω', (∀ l ≤ k, Z l ω = Z l ω') → F ω = F ω') →
      (∑ ω, μ ω * Z k ω * F ω) = ∑ ω, μ ω * X ω * F ω) :
    ∃ M : Ω → ℝ, (∀ k < n, ∀ ω, |Z k ω| ≤ M ω) ∧
      vert μ a M ≤ (a / (a - 1)) ^ a * vert μ a X := by
  let b := a / (a - 1)
  have hab : Real.HolderConjugate a b := Real.holderConjugate_iff_eq_conjExponent ha |>.mpr rfl
  have haux (m : ℕ) (h : m ≤ n) :
      (∑ ω, μ ω * runMax Z m ω ^ a) ≤
      ∑ ω, μ ω * (b * |X ω|) * runMax Z m ω ^ (a - 1) := by
    induction m with
    | zero => simp [runMax, Real.zero_rpow hab.ne_zero, Real.zero_rpow hab.sub_one_ne_zero]
    | succ m ih =>
      have hstep := step_bound hab μ Z X m hμ (hm m h)
      linarith only [hstep, ih (Nat.le_of_succ_le h)]
  refine ⟨runMax Z n, runMax_ge Z n, ?_⟩
  calc
    _ ≤ vert μ a (fun ω => b * |X ω|) := by
      refine max_absorb hab hμ (runMax_nn Z n)
        (fun ω => mul_nonneg hab.symm.pos.le (abs_nonneg _)) ?_
      simpa only [vert, abs_of_nonneg (runMax_nn Z n _)] using haux n le_rfl
    _ = _ := by
      change _ = b ^ a * vert μ a X
      unfold vert
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [abs_of_nonneg (mul_nonneg hab.symm.pos.le (abs_nonneg (X ω))),
        Real.mul_rpow hab.symm.pos.le (abs_nonneg (X ω))]
      ring

end Lewis.Bridge
