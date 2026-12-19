import Lewis.Weights
import Lewis.Transitions

/-! Monotonicity of the squared Hellinger distance and its dyadic integral estimate. -/

noncomputable section
open MeasureTheory Filter Set

namespace Lewis

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
variable {R K : ℝ → V → V → ℝ} {Q : ℝ → ℝ → V → V → ℝ}

private theorem gap_affinity (h : Flow B π R K) (i j : V) {s : ℝ} (hs : 0 < s) :
    gap K s i j = 2 - 2 * ∑ z, Real.sqrt (K s i z) * Real.sqrt (K s j z) := by
  calc
    _ = ∑ z, ((K s i z + K s j z) -
        2 * (Real.sqrt (K s i z) * Real.sqrt (K s j z))) := by
      unfold gap
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sub_sq, Real.sq_sqrt (h.posK s hs i z).le, Real.sq_sqrt (h.posK s hs j z).le]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h.massK s hs.le i,
        h.massK s hs.le j, ← Finset.mul_sum]
      ring

theorem gap_antitone (h : Flow B π R K) (hq : Transitions R K Q) (i j : V) :
    AntitoneOn (fun t => gap K t i j) (Ioi 0) := by
  intro s hs t ht hst
  change 0 < s at hs
  change 0 < t at ht
  change gap K t i j ≤ gap K s i j
  rw [gap_affinity h i j ht, gap_affinity h i j hs]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)) _
  calc
    _ = ∑ z, ∑ x, (Real.sqrt (K s i x) * Real.sqrt (K s j x)) * Q s t x z := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hq.mass s t hs hst, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [hq.evolve s t hs hst i z, hq.evolve s t hs hst j z]
      refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le Finset.univ
        (f := fun x => K s i x * Q s t x z) (g := fun x => K s j x * Q s t x z)
        (fun x => mul_nonneg (h.posK s hs i x).le (hq.nonneg s t hs hst x z))
        (fun x => mul_nonneg (h.posK s hs j x).le (hq.nonneg s t hs hst x z)))
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      rw [Real.sqrt_mul (h.posK s hs i x).le, Real.sqrt_mul (h.posK s hs j x).le,
        mul_mul_mul_comm (Real.sqrt (K s i x)) (Real.sqrt (Q s t x z)),
        Real.mul_self_sqrt (hq.nonneg s t hs hst x z)]

private theorem dyadic_integral {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s)
    (hm : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hstep : ∀ k, 2 * t k ≤ t (k+1)) (n : ℕ) :
    (∑ k ∈ Finset.range n, t k * f (t k)) ≤ 2 * ∫ s in Ioi 0, f s := by
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hi.mono_set fun _ hx => ha.trans_lt hx.1)
  have hhalf (k : ℕ) : 0 < t k / 2 := half_pos (ht k)
  have hsum (m : ℕ) :
      (∑ k ∈ Finset.range m, t k * f (t k)) ≤ 2 * ∫ s in (0 : ℝ)..(t m / 2), f s := by
    induction m with
    | zero =>
      rw [Finset.sum_range_zero]
      exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg_of_forall
        (hhalf 0).le hf)
    | succ k ih =>
      have ha : t k / 2 ≤ t k := half_le_self (ht k).le
      have hb : t k ≤ t (k+1) / 2 := by linarith [hstep k]
      have hc := intervalIntegral.integral_mono_on ha
        (intervalIntegrable_const (c := f (t k))) (hint (hhalf k).le ha)
        (fun s hs => hm (show 0 < s from (hhalf k).trans_le hs.1) (ht k) hs.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hc
      have hd := intervalIntegral.integral_mono_interval (le_refl (t k / 2)) ha hb
        (Eventually.of_forall hf) (hint (hhalf k).le (ha.trans hb))
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl (hhalf k).le) (hint (hhalf k).le (ha.trans hb))]
      linarith only [ih, hc, hd]
  have hn := hsum n
  rw [intervalIntegral.integral_of_le (hhalf n).le] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall hf) Ioc_subset_Ioi_self.eventuallyLE)
    (by norm_num))

theorem gap_dyadic (h : Flow B π R K) (hq : Transitions R K Q) (i j : V)
    (hi : IntegrableOn (fun t => gap K t i j) (Ioi 0))
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hstep : ∀ k, 2 * t k ≤ t (k+1)) (n : ℕ) :
    (∑ k ∈ Finset.range n, t k * gap K (t k) i j) ≤ 2 * weight K i j :=
  dyadic_integral (gap_nn K i j) (gap_antitone h hq i j) hi t ht hstep n

end Lewis
