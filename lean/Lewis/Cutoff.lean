import Lewis.Stopping
import Lewis.Transitions

noncomputable section

open scoped BigOperators

namespace Lewis

variable {V : Type*} [Fintype V]

/-- The part of the input supported on vertices whose envelope budget is at most `c`. -/
def goodPart (R K : ℝ → V → V → ℝ) (t : ℕ → ℝ) (n : ℕ) (g : ℕ → V → ℝ) (c : ℝ)
    (j : ℕ) (x : V) : ℝ := by
  classical
  exact if stoppingBudget n (fun k => envelope R K (t k)) (fun k y => (g k y)^2) x ≤ c
    then g j x else 0

private theorem goodPart_sq (R K : ℝ → V → V → ℝ) (t : ℕ → ℝ) (n : ℕ)
    (g : ℕ → V → ℝ) (c : ℝ) (j : ℕ) (x : V) :
    (goodPart R K t n g c j x)^2 =
      stoppingCutoff n (fun k => envelope R K (t k)) (fun k y => (g k y)^2) c j x := by
  classical
  unfold goodPart stoppingCutoff
  split_ifs
  · rfl
  · norm_num

/-- Pointwise envelope truncation for the squared resolvents on a positive increasing grid. -/
theorem cutoff_bound {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}
    {Q : ℝ → ℝ → V → V → ℝ} (h : Flow B π R K) (hq : Transitions R K Q) (t : ℕ → ℝ)
    (ht : ∀ k, 0 < t k) (hm : Monotone t) (n : ℕ) (g : ℕ → V → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (x : V) :
    (∑ j ∈ Finset.range (n + 1), ∑ y, K (t j) x y * (goodPart R K t n g c j y)^2) ≤ c := by
  have henv (j : ℕ) (z y : V) : 0 ≤ envelope R K (t j) z y :=
    (hq.nonneg (t j) (t j) (ht j) le_rfl z y).trans
      (hq.upper (t j) (t j) (ht j) le_rfl z y)
  have hb := stopping_bound n (fun i j => Q (t i) (t j)) (fun j => K (t j))
    (fun j => envelope R K (t j)) (fun j y => (g j y)^2) hc
    (fun i j hij => hq.nonneg (t i) (t j) (ht i) (hm hij))
    (fun i j hij => hq.mass (t i) (t j) (ht i) (hm hij))
    (fun i => hq.diag (t i) (ht i))
    (fun i j k hij hjk => hq.comp (t i) (t j) (t k) (ht i) (hm hij) (hm hjk))
    (fun j z y => (h.posK (t j) (ht j) z y).le)
    (fun j => h.massK (t j) (ht j).le)
    (fun j => hq.evolve (t 0) (t j) (ht 0) (hm (Nat.zero_le j)))
    henv (fun i j hij => hq.upper (t i) (t j) (ht i) (hm hij))
    (fun j y => sq_nonneg (g j y)) x
  simpa only [goodPart_sq] using hb

end Lewis
