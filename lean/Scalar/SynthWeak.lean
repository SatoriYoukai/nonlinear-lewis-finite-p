import Bridge.Geometry

/-! Distribution estimate for the finite synthesis operator on ordered pairs. -/

open MeasureTheory
noncomputable section

namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B D : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ} {t : ℕ → ℝ}

/-- The identity term in the envelope controls the total input square function. -/
theorem synth_budget_ge (h : Flow B π R K) (ht : ∀ j, 0 < t j)
    (n : ℕ) (g : ℕ → V → ℝ) (x : V) :
    (∑ j ∈ Finset.range (n + 1), (g j x)^2) ≤
      stoppingBudget n (fun j => envelope R K (t j)) (fun j i => (g j i)^2) x := by
  classical
  obtain ⟨Q, hq⟩ := exists_transitions h
  unfold stoppingBudget
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    (g j x)^2 = ∑ y, Q (t j) (t j) x y * (g j y)^2 := by
      simp only [hq.diag (t j) (ht j), ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ ≤ _ := Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (hq.upper (t j) (t j) (ht j) le_rfl x y) (sq_nonneg _)

private theorem synth_sub (K : ℝ → V → V → ℝ) (t : ℕ → ℝ) (m : ℕ)
    (g u : ℕ → V → ℝ) (x : V) :
    synthesis K t m (fun j i => g j i - u j i) x =
      synthesis K t m g x - synthesis K t m u x := by
  simp only [synthesis, action, mul_sub, Finset.sum_sub_distrib]

/-- A level test on the full output is paid for by the squared bad output. -/
private theorem synth_chebyshev {x y s a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hy : (y / s)^2 ≤ 8 * c) :
    (if c < (x / s)^2 / 32 then a * s^2 else 0) * c ≤ a * (x - y)^2 := by
  split
  · rename_i hx
    have hs : s ≠ 0 := by
      intro h
      rw [h, div_zero, zero_pow (by decide : 2 ≠ 0), zero_div] at hx
      exact (not_lt.mpr hc.le) hx
    have hbad : c ≤ ((x - y) / s)^2 := by
      rw [sub_div]
      nlinarith only [hx, hy, hc, sq_nonneg (x / s - 2 * (y / s))]
    rw [div_pow, le_div_iff₀ (sq_pos_of_ne_zero hs)] at hbad
    rw [mul_assoc, mul_comm (s^2)]
    exact mul_le_mul_of_nonneg_left hbad ha
  · rw [zero_mul]
    exact mul_nonneg ha (sq_nonneg _)

/-- The input to the L² estimate is supported on vertices above the threshold. -/
private theorem synth_bad_vertex (h : Flow B π R K) (hπ : ∀ i, 0 < π i)
    (ht : ∀ j, 0 < t j) (n : ℕ) (g : ℕ → V → ℝ) (c : ℝ) (i : V) :
    let θ := stoppingBudget n (fun j => envelope R K (t j)) (fun j i => (g j i)^2)
    let u := goodPart R K t n g c
    π i * (∑ j ∈ Finset.range (n + 1), (g j i - u j i)^2) ≤
      if c < θ i then π i * θ i else 0 := by
  classical
  dsimp only
  split
  · rename_i hi
    simp only [goodPart, if_neg (not_le.mpr hi), sub_zero]
    exact mul_le_mul_of_nonneg_left (synth_budget_ge h ht n g i) (hπ i).le
  · rename_i hi
    simp [goodPart, le_of_not_gt hi]

/-- A distribution bound with squared threshold c, for every positive c.
It holds for the specified flow and requires the L² estimate only on this grid. -/
theorem synth_weak (hG : Graph B D) (hπ : ∀ i, 0 < π i) (h : Flow B π R K)
    (hi : ∀ i j, i ≠ j → IntegrableOn (fun s => gap K s i j) (Set.Ioi 0) ∧
      0 < weight K i j)
    (ht : ∀ j, 0 < t j) (hstep : ∀ j, 2 * t j ≤ t (j+1)) (n : ℕ)
    (hL : ∀ g, energy D (synthesis K t (n+1) g) ≤
      4 * (∑ i, π i * (∑ j ∈ Finset.range (n+1), (g j i)^2)))
    (g : ℕ → V → ℝ) (c : ℝ) (hc : 0 < c) :
    let θ := stoppingBudget n (fun j => envelope R K (t j)) (fun j i => (g j i)^2)
    let f := synthesis K t (n+1) g
    (∑ e : V × V, if c < ((f e.1 - f e.2) / lengths K e.1 e.2)^2 / 32
      then D e.1 e.2 * (lengths K e.1 e.2)^2 else 0) * c ≤
      4 * (∑ i, if c < θ i then π i * θ i else 0) := by
  obtain ⟨Q, hq⟩ := exists_transitions h
  have hm : Monotone t := monotone_nat_of_le_succ fun j => by
    linarith only [hstep j, ht j]
  let u := goodPart R K t n g c
  let b : ℕ → V → ℝ := fun j i => g j i - u j i
  let v := synthesis K t (n+1) u
  have hv (i : V) : varianceSum K t (n+1) u i ≤ c :=
    cutoff_bound h hq t ht hm n g hc.le i
  have hgood (x y : V) : ((v x - v y) / lengths K x y)^2 ≤ 8 * c := by
    by_cases hxy : x = y
    · subst y
      rw [sub_self, zero_div, zero_pow (by decide : 2 ≠ 0)]
      positivity
    exact (synthesis_pointwise h hq x y (hi x y hxy).1 (hi x y hxy).2 t ht hstep (n+1) u).trans
      (by linarith only [hv x, hv y])
  dsimp only
  refine le_trans ?_ ((hL b).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => synth_bad_vertex h hπ ht n g c i) (by norm_num)))
  unfold energy
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold b
  rw [synth_sub, synth_sub]
  refine (synth_chebyshev (x := synthesis K t (n+1) g x - synthesis K t (n+1) g y)
    (hG.dnn x y) hc (hgood x y)).trans_eq ?_
  unfold v
  ring

end Lewis.Bridge
