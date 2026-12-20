import Scalar.Basic
import Scalar.MaxHolder

/-! Duality for the stopping budget, using the maximal estimates at the conjugate exponent. -/

noncomputable section
namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ}

private theorem env_pair (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) {t : ℝ} (ht : 0 < t) (f v : V → ℝ) :
    (∑ x, π x * (∑ y, envelope R K t x y * f y) * v x) =
      ∑ y, π y * f y * (v y + 2 * rowMap (R t) v y + rowMap (K t) v y) := by
  classical
  have hbal (x y : V) : π x * envelope R K t x y = π y * envelope R K t y x := by
    by_cases hxy : x = y
    · subst y; rfl
    simp only [envelope, if_neg hxy, if_neg (Ne.symm hxy), zero_add]
    linear_combination 2 * balanceR h hs hπ ht x y + balanceK h hs hπ ht x y
  have happ (y : V) :
      (∑ x, envelope R K t y x * v x) = v y + 2 * rowMap (R t) v y + rowMap (K t) v y := by
    simp [envelope, rowMap, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  simp_rw [← happ]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc (π x), hbal x y]
  ring

private theorem budget_pair (h : Flow B π R K) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (n : ℕ)
    (g : ℕ → V → ℝ) (v M N : V → ℝ)
    (hm : ∀ j ≤ n, ∀ i, |rowMap (R (t j)) v i| ≤ M i)
    (hn : ∀ j ≤ n, ∀ i, |rowMap (K (t j)) v i| ≤ N i) :
    (∑ i, π i * stoppingBudget n (fun j => envelope R K (t j))
      (fun j x => (g j x)^2) i * v i) ≤
    ∑ i, π i * (∑ j ∈ Finset.range (n+1), (g j i)^2) * (v i + 2 * M i + N i) := by
  let F (j : ℕ) (i : V) := ∑ y, envelope R K (t j) i y * (g j y)^2
  change (∑ i, π i * (∑ j ∈ Finset.range (n+1), F j i) * v i) ≤ _
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold F
  rw [env_pair h hs hπ (ht j) (fun i => (g j i)^2) v]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hπ i).le (sq_nonneg _))
  have hr := (le_abs_self _).trans (hm j hj' i)
  have hk := (le_abs_self _).trans (hn j hj' i)
  linarith only [hr, hk]

theorem theta_est {q C : ℝ} (hq : 1 < q) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {V : Type*} [Fintype V] (B : V → V → ℝ) (π : V → ℝ)
      (R K : ℝ → V → V → ℝ), (∀ i j, B i j = B j i) → (∀ i, 0 < π i) →
      Flow B π R K → ∀ (t : ℕ → ℝ), (∀ j, 0 < t j) → ∀ n : ℕ,
      (∀ f : V → ℝ, ∃ M : V → ℝ, (∀ j ≤ n, ∀ x, |rowMap (K (t j)) f x| ≤ M x) ∧
        vert π (q / (q-1)) M ≤ C * vert π (q / (q-1)) f) →
      (∀ f : V → ℝ, ∃ M : V → ℝ, (∀ j ≤ n, ∀ x, |rowMap (R (t j)) f x| ≤ M x) ∧
        vert π (q / (q-1)) M ≤ C * vert π (q / (q-1)) f) →
      ∀ g : ℕ → V → ℝ, vert π q (stoppingBudget n (fun j => envelope R K (t j))
        (fun j i => (g j i)^2)) ≤ C' * vert π q (fun i => ∑ j ∈ Finset.range (n+1), (g j i)^2) := by
  have hqa : Real.HolderConjugate q (q / (q-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  refine ⟨(1 + 3 * C ^ (1 / (q / (q-1)))) ^ q, by positivity, ?_⟩
  intro V _ B π R K hs hπ h t ht n hk hr g
  refine max_dual_bound (fun i => (hπ i).le) hqa hC _ _ ?_ ?_
  · intro i
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ?_ (sq_nonneg _)
    unfold envelope
    exact add_nonneg (add_nonneg (by split <;> norm_num)
      (mul_nonneg (by norm_num) (h.posR _ (ht j) i y).le)) (h.posK _ (ht j) i y).le
  · intro v
    obtain ⟨M, hm, hm'⟩ := hr v
    obtain ⟨N, hn, hn'⟩ := hk v
    exact ⟨M, N, hm', hn', budget_pair h hs hπ t ht n g v M N hm hn⟩

end Lewis.Bridge
