import Mathlib

/-! Scalar integral for reproducing the gradient. We average with du/(2u).
After y = √(tλ) the kernel is a continuous rational function. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Lewis.Bridge.Recovery

def rho (x : ℝ) : ℝ := ((1 + x)^2)⁻¹

def kernel (y : ℝ) : ℝ := rho (y^2) * (rho (y^2) - rho (2 * y^2))

def profile (x : ℝ) : ℝ := Real.sqrt x * kernel (Real.sqrt x)

def primitive (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, kernel y

def gamma : ℝ := ∫ y in Ioi (0 : ℝ), kernel y

theorem profile_eq {x : ℝ} (hx : 0 ≤ x) :
    profile x = Real.sqrt x * (rho x * (rho x - rho (2*x))) := by
  rw [profile, kernel, Real.sq_sqrt hx]

theorem kernel_cont : Continuous kernel := by
  unfold kernel rho
  fun_prop (disch := intro x; positivity)

theorem profile_cont : Continuous profile :=
  Real.continuous_sqrt.mul (kernel_cont.comp Real.continuous_sqrt)

theorem kernel_pos {y : ℝ} (hy : 0 < y) : 0 < kernel y := by
  have hy2 : 0 < y^2 := sq_pos_of_pos hy
  have hl : 1 + y^2 < 1 + 2*y^2 := by linarith
  unfold kernel rho
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rw [inv_lt_inv₀ (by positivity) (by positivity)]
  exact pow_lt_pow_left₀ hl (by positivity) (by norm_num)

private theorem kernel_bounds (y : ℝ) : 0 ≤ kernel y ∧ kernel y ≤ (1 + y^2)⁻¹ := by
  have ha : 0 ≤ rho (y^2) := by unfold rho; positivity
  have hb : 0 ≤ rho (2*y^2) := by unfold rho; positivity
  have hc : rho (2*y^2) ≤ rho (y^2) := by
    unfold rho
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg y]) _
  have hd : rho (y^2) ≤ (1 + y^2)⁻¹ := by
    unfold rho
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (y^2), sq_nonneg y]
  have h1 : rho (y^2) ≤ 1 := hd.trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y]))
  exact ⟨mul_nonneg ha (sub_nonneg.mpr hc),
    (mul_le_of_le_one_right ha ((sub_le_self _ hb).trans h1)).trans hd⟩

theorem kernel_integrable : Integrable kernel := by
  refine integrable_inv_one_add_sq.mono' kernel_cont.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds y).1]
    exact (kernel_bounds y).2

theorem gamma_pos : 0 < gamma := by
  have hh : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] kernel :=
    ae_of_all _ fun y => (kernel_bounds y).1
  rw [gamma, setIntegral_pos_iff_support_of_nonneg_ae hh kernel_integrable.integrableOn,
    Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support kernel from
      fun _ hy => (kernel_pos hy).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (kernel x) x :=
  intervalIntegral.integral_hasDerivAt_right (kernel_cont.intervalIntegrable _ _)
    kernel_cont.aestronglyMeasurable.stronglyMeasurableAtFilter kernel_cont.continuousAt

theorem primitive_zero : primitive 0 = 0 := by simp [primitive]

theorem primitive_top : Tendsto primitive atTop (𝓝 gamma) :=
  intervalIntegral_tendsto_integral_Ioi 0 kernel_integrable.integrableOn tendsto_id

theorem scaled_deriv {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x => primitive (Real.sqrt (x * a))) (profile (u*a) / (2*u)) u := by
  have hx := mul_pos hu ha
  have hd : HasDerivAt (fun x : ℝ => x * a) a u := by
    simpa only [one_mul] using (hasDerivAt_id' u).mul_const a
  have hs := (primitive_deriv (Real.sqrt (u*a))).comp u (hd.sqrt hx.ne')
  have he : profile (u*a) / (2*u) =
      kernel (Real.sqrt (u*a)) * (a / (2 * Real.sqrt (u*a))) := by
    unfold profile
    have hp := Real.sqrt_pos.mpr hx
    field_simp
    rw [Real.sq_sqrt hx.le]
  rw [he]
  exact hs

theorem profile_integrable (a : ℝ) :
    IntervalIntegrable (fun u => profile (u*a) / (2*u)) volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  refine (profile_cont.comp (continuous_id.mul continuous_const)).continuousOn.div
    (continuous_const.mul continuous_id).continuousOn ?_
  intro u hu
  have hp : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  exact (mul_pos (by norm_num) hp).ne'

theorem profile_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in (1 : ℝ)..2, profile (u*a) / (2*u)) =
      primitive (Real.sqrt (2*a)) - primitive (Real.sqrt a) := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    simp [profile]
  have hd (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) 2) :=
    scaled_deriv hp (show 0 < u by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hu
      exact zero_lt_one.trans_le hu.1)
  simpa only [one_mul] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (profile_integrable a)

end Lewis.Bridge.Recovery
