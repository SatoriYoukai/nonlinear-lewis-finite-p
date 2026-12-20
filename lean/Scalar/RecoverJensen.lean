import Bridge.Defs

/-! Convex averaging of the finite edge moments on [1, 2]. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Lewis.Bridge.Recovery

private theorem div_weight_integrable {F : ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun u => F u / (2*u)) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (1:ℝ) ≤ 2)
  refine hF.continuousOn.div (continuous_const.mul continuous_id).continuousOn ?_
  intro u hu
  have hp : 0 < u := zero_lt_one.trans_le hu.1
  exact (mul_pos (by norm_num) hp).ne'

theorem unit_jensen {F : ℝ → ℝ} (hF : Continuous F) {r : ℝ} (hr : 1 ≤ r) :
    |∫ u in (1 : ℝ)..2, F u / (2*u)| ^ r ≤ ∫ u in (1 : ℝ)..2, |F u| ^ r := by
  have hr0 := zero_le_one.trans hr
  have hu : (1:ℝ) ≤ 2 := by norm_num
  have ha : |∫ u in (1 : ℝ)..2, F u / (2*u)| ≤ ∫ u in (1 : ℝ)..2, |F u| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_
    refine intervalIntegral.integral_mono_on hu (div_weight_integrable hF).abs
      (hF.abs.intervalIntegrable _ _) ?_
    intro u h
    have h1 : 1 ≤ 2 * u := by linarith [h.1]
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le h1)]
    exact div_le_self (abs_nonneg _) h1
  refine (Real.rpow_le_rpow (abs_nonneg _) ha hr0).trans ?_
  rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hu]
  let μ := volume.restrict (Ioc (1:ℝ) 2)
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hi : Integrable (fun u => |F u|) μ := (hF.abs.intervalIntegrable 1 2).1
  have hi' : Integrable (fun u => |F u| ^ r) μ :=
    ((hF.abs.rpow_const fun _ => Or.inr hr0).intervalIntegrable 1 2).1
  exact (convexOn_rpow hr).map_integral_le
    (Real.continuous_rpow_const hr0).continuousOn isClosed_Ici
    (ae_of_all μ fun u => abs_nonneg (F u)) hi hi'

variable {V : Type*} [Fintype V]

def integrated (F : ℝ → V → ℝ) (i : V) : ℝ :=
  ∫ u in (1 : ℝ)..2, F u i / (2*u)

omit [Fintype V] in
private theorem integrated_diff {F : ℝ → V → ℝ} (hF : ∀ i, Continuous (fun u => F u i))
    (i j : V) (d : ℝ) :
    (integrated F i - integrated F j) / d =
      ∫ u in (1 : ℝ)..2, ((F u i - F u j) / d) / (2*u) := by
  rw [integrated, integrated, ← intervalIntegral.integral_sub
    (div_weight_integrable (hF i)) (div_weight_integrable (hF j)),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← sub_div, div_right_comm]

theorem edge_integrated_le {F : ℝ → V → ℝ} (hF : ∀ i, Continuous (fun u => F u i))
    {D : V → V → ℝ} (hD : ∀ i j, 0 ≤ D i j) (σ : V → V → ℝ) {r L : ℝ}
    (hr : 1 ≤ r) (hL : ∀ u, 0 < u → edge D σ r (F u) ≤ L) :
    edge D σ r (integrated F) ≤ L := by
  let G (i j : V) (u : ℝ) := D i j * σ i j ^ 2 * |(F u i - F u j) / σ i j| ^ r
  have hc (i j : V) : Continuous (G i j) :=
    continuous_const.mul ((((hF i).sub (hF j)).div_const _).abs.rpow_const
      (fun _ => Or.inr (zero_le_one.trans hr)))
  have hc' (i : V) : Continuous (fun u => ∑ j, G i j u) :=
    continuous_finsetSum _ fun j _ => hc i j
  have hc'' : Continuous (fun u => edge D σ r (F u)) :=
    continuous_finsetSum _ fun i _ => hc' i
  have hu : (1:ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ ∫ u in (1 : ℝ)..2, edge D σ r (F u) := by
      change _ ≤ ∫ u in (1 : ℝ)..2, ∑ i, ∑ j, G i j u
      rw [intervalIntegral.integral_finsetSum (f := fun i u => ∑ j, G i j u)
        (fun i _ => (hc' i).intervalIntegrable _ _)]
      unfold edge
      refine Finset.sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (f := G i)
        (fun j _ => (hc i j).intervalIntegrable _ _)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integrated_diff hF]
      unfold G
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (unit_jensen (((hF i).sub (hF j)).div_const _) hr)
        (mul_nonneg (hD i j) (sq_nonneg _))
    _ ≤ ∫ _u in (1:ℝ)..2, L := by
      refine intervalIntegral.integral_mono_on hu (hc''.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      exact fun u h => hL u (zero_lt_one.trans_le h.1)
    _ = L := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end Lewis.Bridge.Recovery
