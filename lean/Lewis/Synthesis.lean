import Lewis.Dyadic

/-!
# Pointwise synthesis bound

First apply Cauchy–Schwarz to one pair of probability rows, then to the
finite sequence of times. The time integral of the Hellinger gap normalizes
the edge. The grid may have any successive ratios at least two.
-/

noncomputable section
open MeasureTheory

namespace Lewis

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ} {Q : ℝ → ℝ → V → V → ℝ}

def action (P : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ := ∑ z, P x z * g z

def synthesis (K : ℝ → V → V → ℝ) (t : ℕ → ℝ) (n : ℕ) (g : ℕ → V → ℝ) (x : V) : ℝ :=
  ∑ k ∈ Finset.range n, Real.sqrt (t k) * action (K (t k)) (g k) x

def varianceSum (K : ℝ → V → V → ℝ) (t : ℕ → ℝ) (n : ℕ) (g : ℕ → V → ℝ) (x : V) : ℝ :=
  ∑ k ∈ Finset.range n, action (K (t k)) (fun z => (g k z)^2) x

private theorem entry_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℝ) :
    (a * u - b * u)^2 ≤ (Real.sqrt a - Real.sqrt b)^2 * (2 * (a * u^2 + b * u^2)) := by
  have hf : a * u - b * u =
      (Real.sqrt a - Real.sqrt b) * ((Real.sqrt a + Real.sqrt b) * u) := by
    rw [← mul_assoc, mul_comm (Real.sqrt a - Real.sqrt b), ← sq_sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, sub_mul]
  rw [hf, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h : (Real.sqrt a + Real.sqrt b)^2 ≤ 2 * (a + b) := by
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg u)).trans_eq (by ring)

theorem row_comparison (h : Flow B π R K) {s : ℝ} (hs : 0 < s)
    (x y : V) (g : V → ℝ) :
    (action (K s) g x - action (K s) g y)^2 ≤ gap K s x y *
      (2 * (action (K s) (fun z => g z ^ 2) x + action (K s) (fun z => g z ^ 2) y)) := by
  unfold action gap
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _) ?_ ?_
  · intro z _
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (h.posK s hs x z).le (sq_nonneg _))
      (mul_nonneg (h.posK s hs y z).le (sq_nonneg _)))
  · exact fun z _ => entry_comparison (h.posK s hs x z).le (h.posK s hs y z).le (g z)

/-- Pointwise inequality (7), for the unnormalized numerator. -/
theorem synthesis_sq_le (h : Flow B π R K) (hq : Transitions R K Q)
    (x y : V) (hi : IntegrableOn (fun s => gap K s x y) (Set.Ioi 0))
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hstep : ∀ k, 2 * t k ≤ t (k+1))
    (n : ℕ) (g : ℕ → V → ℝ) :
    (synthesis K t n g x - synthesis K t n g y)^2 ≤
      weight K x y * (4 * (varianceSum K t n g x + varianceSum K t n g y)) := by
  let v (k : ℕ) (i : V) := action (K (t k)) (fun z => (g k z)^2) i
  have hv (k : ℕ) (i : V) : 0 ≤ v k i :=
    Finset.sum_nonneg fun z _ => mul_nonneg (h.posK (t k) (ht k) i z).le (sq_nonneg _)
  have hc : (synthesis K t n g x - synthesis K t n g y)^2 ≤
      (∑ k ∈ Finset.range n, t k * gap K (t k) x y) *
      (∑ k ∈ Finset.range n, 2 * (v k x + v k y)) := by
    unfold synthesis
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun k _ => mul_nonneg (ht k).le (gap_nn K x y (t k)))
      (fun k _ => mul_nonneg (by norm_num) (add_nonneg (hv k x) (hv k y))) ?_
    intro k _
    rw [← mul_sub, mul_pow, Real.sq_sqrt (ht k).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (row_comparison h (ht k) x y (g k)) (ht k).le
  refine hc.trans ((mul_le_mul_of_nonneg_right (gap_dyadic h hq x y hi t ht hstep n)
    (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num)
      (add_nonneg (hv k x) (hv k y)))).trans_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  unfold v varianceSum
  ring

theorem synthesis_pointwise (h : Flow B π R K) (hq : Transitions R K Q)
    (x y : V) (hi : IntegrableOn (fun s => gap K s x y) (Set.Ioi 0))
    (hw : 0 < weight K x y)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hstep : ∀ k, 2 * t k ≤ t (k+1))
    (n : ℕ) (g : ℕ → V → ℝ) :
    ((synthesis K t n g x - synthesis K t n g y) / Real.sqrt (weight K x y))^2 ≤
      4 * (varianceSum K t n g x + varianceSum K t n g y) := by
  rw [div_pow, Real.sq_sqrt hw.le, div_le_iff₀ hw, mul_comm _ (weight K x y)]
  exact synthesis_sq_le h hq x y hi t ht hstep n g

end Lewis
