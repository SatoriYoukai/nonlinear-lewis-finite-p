import Scalar.RecoverKernel

/-! Integrating the dyadic multiplier over the starting scale telescopes.
We use the window of exponents from −n through n, indexed by naturals. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Lewis.Bridge.Recovery

def scale (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

def block (a : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, profile (u * (a * 2^j))

theorem block_cont (a : ℝ) (m : ℕ) : Continuous (block a m) :=
  continuous_finsetSum _ fun _ _ => profile_cont.comp (continuous_id.mul continuous_const)

theorem block_integrable (a : ℝ) (m : ℕ) :
    IntervalIntegrable (fun u => block a m u / (2*u)) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  refine (block_cont a m).continuousOn.div (continuous_const.mul continuous_id).continuousOn ?_
  intro u hu
  have hp : 0 < u := zero_lt_one.trans_le hu.1
  exact (mul_pos (by norm_num) hp).ne'

theorem block_integral {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (∫ u in (1 : ℝ)..2, block a m u / (2*u)) =
      primitive (Real.sqrt (a * 2^m)) - primitive (Real.sqrt a) := by
  let P (j : ℕ) := primitive (Real.sqrt (a * 2^j))
  let F (j : ℕ) (u : ℝ) := profile (u * (a * 2^j)) / (2*u)
  have he (j : ℕ) : (∫ u in (1 : ℝ)..2, F j u) = P (j+1) - P j := by
    unfold F P
    rw [profile_integral (by positivity), show a * 2^(j+1) = 2*(a*2^j) by rw [pow_succ]; ring]
  simp only [block, Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum (f := F) (fun j _ => profile_integrable _)]
  simp only [he, Finset.sum_range_sub]
  simp [P]

def coeff (a : ℝ) (n : ℕ) : ℝ :=
  ∫ u in (1 : ℝ)..2, block (scale n * a) (n+n+1) u / (2*u)

theorem coeff_formula {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    coeff a n = primitive (Real.sqrt (2^n * (2*a))) -
      primitive (Real.sqrt (scale n * a)) := by
  have hs : scale n * a * 2^(n+n+1) = 2^n * (2*a) := by
    rw [scale, pow_succ, pow_add]
    field_simp
  rw [coeff, block_integral (mul_nonneg (scale_pos n).le ha), hs]

theorem coeff_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (coeff a) atTop (𝓝 gamma) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hu := primitive_top.comp (Real.tendsto_sqrt_atTop.comp
    (ht.atTop_mul_const (show 0 < 2*a by positivity)))
  have hl : Tendsto (fun n => Real.sqrt (scale n * a)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using (hs.mul_const a).sqrt
  have hz := (primitive_deriv 0).continuousAt.tendsto.comp hl
  simpa only [Function.comp_def, primitive_zero, sub_zero, show coeff a =
    (fun n => primitive (Real.sqrt (2^n * (2*a))) - primitive (Real.sqrt (scale n * a)))
    from funext (coeff_formula ha.le)] using! hu.sub hz

end Lewis.Bridge.Recovery
