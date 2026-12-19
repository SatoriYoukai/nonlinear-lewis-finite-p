import Lewis.Defs
import Lewis.Scalar

/-!
# The entropy estimate for the square of the resolvent

The derivative of the entropy of R involves L K, where K = R².
The resolvent identity gives a sign on replacing log R by log K.
The two logarithms here are *entrywise*. We use the continuous extension
of x log x at 0 and differentiate only at positive times.
-/

noncomputable section
namespace Lewis

variable {V : Type*} [Fintype V] {B D : V → V → ℝ} {π : V → ℝ}
  {R K : ℝ → V → V → ℝ}

theorem green_identity (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (f g : V → ℝ) :
    2 * (∑ i, π i * (lap B π f i * g i)) =
      ∑ i, ∑ j, B i j * (f i - f j) * (g i - g j) := by
  let a (i j : V) := B i j * (f i - f j) * g i
  have ha : ∑ i, π i * (lap B π f i * g i) = ∑ i, ∑ j, a i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold lap a
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hπ i).ne', one_mul, Finset.sum_mul]
  rw [ha, two_mul]
  calc
    _ = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) := by
      exact congrArg (fun b => (∑ i, ∑ j, a i j) + b) Finset.sum_comm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold a
      rw [hs j i]
      ring

theorem column_bound (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i)
    (hπ : ∀ i, 0 < π i) (hd : Dominates B D) (f q : V → ℝ)
    (hf : ∀ i, 0 < f i) (hq : ∀ i, 0 < q i) {t : ℝ} (ht : 0 < t)
    (he : ∀ i, q i - f i = t * lap B π f i) :
    2 * energy D (fun i => Real.sqrt (f i)) ≤
      ∑ i, π i * (lap B π f i * (Real.log (q i) + 1)) := by
  have hw : 4 * energy B (fun i => Real.sqrt (f i)) ≤
      2 * (∑ i, π i * (lap B π f i * (Real.log (f i) + 1))) := by
    rw [green_identity hs hπ f (fun i => Real.log (f i) + 1)]
    unfold energy
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_sub_add_right_eq_sub, mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (log_sqrt_gap (hf i) (hf j)) (hb i j)
  calc
    _ ≤ 2 * energy B (fun i => Real.sqrt (f i)) :=
      mul_le_mul_of_nonneg_left (hd _) (by norm_num)
    _ ≤ ∑ i, π i * (lap B π f i * (Real.log (f i) + 1)) := by linarith only [hw]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hπ i).le
      rw [mul_add, mul_add]
      exact add_le_add (log_flux_le (hf i) (hq i) ht.le (he i)) le_rfl

def entropy (π : V → ℝ) (R : ℝ → V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ z, ∑ i, π i * -(R t i z * Real.log (R t i z))

def rate (B : V → V → ℝ) (π : V → ℝ) (R K : ℝ → V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ z, ∑ i, π i * (lap B π (fun j => K t j z) i * (Real.log (R t i z) + 1))

theorem entropy_continuous (h : Flow B π R K) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (entropy π R) t := by
  unfold entropy
  refine tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun i _ => ?_
  exact continuousAt_const.mul
    (Real.continuous_mul_log.continuousAt.comp (h.contR t ht i z)).neg

theorem entropy_deriv (h : Flow B π R K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (entropy π R) (rate B π R K t) t := by
  unfold entropy rate
  refine HasDerivAt.fun_sum fun z _ => HasDerivAt.fun_sum fun i _ => ?_
  have hg := (((Real.hasDerivAt_mul_log (h.posR t ht i z).ne').comp t
    (h.diffR t ht i z)).neg).const_mul (π i)
  simpa only [Function.comp_def, Pi.neg_apply, mul_neg, neg_mul, neg_neg, mul_comm (Real.log _ + 1)] using! hg

theorem entropy_rate_lower (h : Flow B π R K) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    (hd : Dominates B D) {t : ℝ} (ht : 0 < t) :
    2 * dissipation D K t ≤ rate B π R K t := by
  unfold dissipation rate
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  exact column_bound hb hs hπ hd (fun j => K t j z) (fun j => R t j z)
    (fun i => h.posK t ht i z) (fun i => h.posR t ht i z) ht (fun i => h.flux t ht i z)

theorem entropy_zero (h : Flow B π R K) : entropy π R 0 = 0 := by
  classical
  have hi (i z : V) : R 0 i z = if i = z then 1 else 0 := by
    simpa using h.inverse 0 le_rfl i z
  unfold entropy
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases hiz : i = z <;> simp [hi, hiz]

theorem entropy_bound [Nonempty V] (h : Flow B π R K) (hπ : ∀ i, 0 < π i)
    {t : ℝ} (ht : 0 < t) :
    entropy π R t ≤ (∑ i, π i) * Real.log (Fintype.card V) := by
  unfold entropy
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (row_entropy_bounds _ (h.posR t ht i) (h.massR t ht.le i)).2 (hπ i).le

/-- Because ordered pairs are used, the factor 2 here is 4 on unordered edges. -/
theorem entropy_integral [Nonempty V] (h : Flow B π R K) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i) (hd : Dominates B D)
    (T : ℝ) (ht : 0 ≤ T) :
    2 * (∫ t in (0 : ℝ)..T, dissipation D K t) ≤
      (∑ i, π i) * Real.log (Fintype.card V) := by
  have hc : ContinuousOn (entropy π R) (Set.Icc 0 T) :=
    fun _ hx => (entropy_continuous h hx.1).continuousWithinAt
  have hD : ContinuousOn (fun t => 2 * dissipation D K t) (Set.Icc 0 T) :=
    fun _ hx => (continuousAt_const.mul (cont_dissipation h D hx.1)).continuousWithinAt
  have hgap := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := rate B π R K)
    ht hc (fun _ hx => (entropy_deriv h hx.1).hasDerivWithinAt)
    hD.integrableOn_Icc (fun _ hx => entropy_rate_lower h hb hs hπ hd hx.1)
  rw [intervalIntegral.integral_const_mul, entropy_zero h, sub_zero] at hgap
  rcases ht.eq_or_lt with he | hp
  · subst T
    rw [entropy_zero h] at hgap
    refine hgap.trans (mul_nonneg (Finset.sum_nonneg fun i _ => (hπ i).le) ?_)
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := V))
  · exact hgap.trans (entropy_bound h hπ hp)

end Lewis
