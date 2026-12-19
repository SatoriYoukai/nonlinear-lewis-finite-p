import Lewis.Defs

/-! Pass from finite-time dissipation estimates to Hellinger weights.
The coefficient on every off-diagonal pair of B is assumed positive. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Lewis

variable {V : Type*} [Fintype V]
variable {B D : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

def weight (K : ℝ → V → V → ℝ) (i j : V) : ℝ :=
  ∫ t in Ioi (0 : ℝ), gap K t i j

theorem gap_nn (K : ℝ → V → V → ℝ) (i j : V) (t : ℝ) :
    0 ≤ gap K t i j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gap_cont (h : Flow B π R K) (i j : V) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (fun s => gap K s i j) t := by
  unfold gap
  refine tendsto_finsetSum _ fun z _ => ?_
  exact (((h.contK t ht i z).sqrt).sub (h.contK t ht j z).sqrt).pow 2

private theorem gap_initial (h : Flow B π R K) (i j : V) (hij : i ≠ j) :
    0 < gap K 0 i j := by
  classical
  have hr (a b : V) : R 0 a b = if a = b then 1 else 0 := by
    simpa using h.inverse 0 le_rfl a b
  have hk (a b : V) : K 0 a b = if a = b then 1 else 0 := by
    rw [h.square 0 le_rfl]
    simp [hr]
  unfold gap
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
  simp [hk, Ne.symm hij]

private theorem weight_positive (h : Flow B π R K) (i j : V) (hij : i ≠ j)
    (hi : IntegrableOn (fun t => gap K t i j) (Ioi 0)) : 0 < weight K i j := by
  have hc : ContinuousOn (fun t => gap K t i j) (Icc 0 1) :=
    fun _ ht => (gap_cont h i j ht.1).continuousWithinAt
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) zero_lt_one continuousOn_const hc
    (fun t _ => gap_nn K i j t) ⟨0, ⟨le_rfl, zero_le_one⟩, gap_initial h i j hij⟩
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at hp
  have hp' : 0 < ∫ t in Ioc (0 : ℝ) 1, gap K t i j := by simpa using hp
  exact hp'.trans_le (setIntegral_mono_set hi
    (Eventually.of_forall (gap_nn K i j)) (Ioc_subset_Ioi_self.eventuallyLE))

private theorem diss_eq (D : V → V → ℝ) (K : ℝ → V → V → ℝ) (t : ℝ) :
    dissipation D K t = ∑ i, ∑ j, D i j * gap K t i j := by
  unfold dissipation energy gap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem diss_integral (h : Flow B π R K) (hd : ∀ i j, 0 ≤ D i j)
    {C : ℝ} (b : ∀ T : ℝ, 0 ≤ T → 2 * (∫ t in (0 : ℝ)..T, dissipation D K t) ≤ C) :
    IntegrableOn (dissipation D K) (Ioi 0) ∧ 2 * (∫ t in Ioi 0, dissipation D K t) ≤ C := by
  have hn (t : ℝ) : 0 ≤ dissipation D K t := by
    rw [diss_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hd i j) (gap_nn K i j t)
  have hi : IntegrableOn (dissipation D K) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C / 2) 0 ?_
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop) ?_
    · intro T
      have hc : ContinuousOn (dissipation D K) (Icc 0 T) :=
        fun _ ht => (cont_dissipation h D ht.1).continuousWithinAt
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have he (s : ℝ) : ‖dissipation D K s‖ = dissipation D K s := Real.norm_of_nonneg (hn s)
      simp only [he, id_eq]
      linarith [b T hT]
  refine ⟨hi, le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)).const_mul 2) ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT using b T hT

private theorem gap_integrable (h : Flow B π R K)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (hi : IntegrableOn (dissipation B K) (Ioi 0)) (i j : V) :
    IntegrableOn (fun t => gap K t i j) (Ioi 0) := by
  by_cases hij : i = j
  · subst j
    simp [gap]
  have hc : ContinuousOn (fun t => B i j * gap K t i j) (Ioi 0) :=
    fun t ht => (continuousAt_const.mul (gap_cont h i j (le_of_lt ht))).continuousWithinAt
  have hn (t : ℝ) (x y : V) : 0 ≤ B x y * gap K t x y :=
    mul_nonneg (hb x y) (gap_nn K x y t)
  unfold IntegrableOn at hi ⊢
  refine (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hb' i j hij).ne') _).mp ?_
  refine hi.mono_nonneg (hc.aestronglyMeasurable measurableSet_Ioi)
    (Eventually.of_forall fun t => hn t i j) (Eventually.of_forall fun t => ?_)
  rw [diss_eq]
  calc
    _ ≤ ∑ y, B i y * gap K t i y :=
      Finset.single_le_sum (fun y _ => hn t i y) (Finset.mem_univ j)
    _ ≤ ∑ x, ∑ y, B x y * gap K t x y :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hn t x y)
        (Finset.mem_univ i)

private theorem integral_diss_eq (D : V → V → ℝ)
    (hi : ∀ i j, IntegrableOn (fun t => gap K t i j) (Ioi 0)) :
    (∫ t in Ioi 0, dissipation D K t) = ∑ i, ∑ j, D i j * weight K i j := by
  have ha (i j : V) : Integrable (fun t => D i j * gap K t i j)
      (volume.restrict (Ioi 0)) := Integrable.const_mul (hi i j) _
  have hr (i : V) : Integrable (fun t => ∑ j, D i j * gap K t i j)
      (volume.restrict (Ioi 0)) :=
    integrable_finsetSum _ (f := fun j t => D i j * gap K t i j) (fun j _ => ha i j)
  simp only [diss_eq]
  rw [integral_finsetSum _ (f := fun i t => ∑ j, D i j * gap K t i j) (fun i _ => hr i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (f := fun j t => D i j * gap K t i j) (fun j _ => ha i j)]
  simp only [integral_const_mul, weight]

theorem weights_of_bounds (h : Flow B π R K)
    (hb : ∀ i j, 0 ≤ B i j) (hb' : ∀ i j, i ≠ j → 0 < B i j)
    (bound : ∀ T : ℝ, 0 ≤ T → 2 * (∫ t in (0 : ℝ)..T, dissipation B K t) ≤
      (∑ i, π i) * Real.log (Fintype.card V))
    (boundD : ∀ T : ℝ, 0 ≤ T → 2 * (∫ t in (0 : ℝ)..T, dissipation D K t) ≤
      (∑ i, π i) * Real.log (Fintype.card V))
    (hd : ∀ i j, 0 ≤ D i j) :
    (∀ i j, i ≠ j → IntegrableOn (fun t => gap K t i j) (Ioi 0) ∧ 0 < weight K i j) ∧
    2 * (∑ i, ∑ j, D i j * weight K i j) ≤ (∑ i, π i) * Real.log (Fintype.card V) := by
  have hi := gap_integrable h hb hb' (diss_integral h hb bound).1
  refine ⟨fun i j hij => ⟨hi i j, weight_positive h i j hij (hi i j)⟩, ?_⟩
  rw [← integral_diss_eq D hi]
  exact (diss_integral h hd boundD).2

end Lewis
