import Mathlib

/-!
A finite family of real Lp functions gives a vector-valued integrable map
of pointwise distance powers. Its integral is the distance-power vector.
The identity uses Lp.dist_def, so the pointwise subtraction is unambiguous
even though representatives are only fixed almost everywhere.
-/

noncomputable section
open MeasureTheory Set

namespace Lewis.Bridge

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem input_integrable (hp : 0 < p) (f g : Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun x => |f x - g x| ^ p) μ := by
  have hfg := (Lp.memLp f).sub (Lp.memLp g)
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa only [ENNReal.toReal_ofReal hp.le, Pi.sub_apply, Real.norm_eq_abs] using
    hfg.integrable_norm_rpow h0 ENNReal.ofReal_ne_top

theorem input_integral (hp : 0 < p) (f g : Lp ℝ (ENNReal.ofReal p) μ) :
    (∫ x, |f x - g x| ^ p ∂μ) = dist f g ^ p := by
  have hfg := (Lp.memLp f).sub (Lp.memLp g)
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [Lp.dist_def, toReal_eLpNorm hfg.1,
    lpNorm_eq_integral_norm_rpow_toReal h0 ENNReal.ofReal_ne_top hfg.1,
    ENNReal.toReal_ofReal hp.le]
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact (Real.rpow_inv_rpow
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hp.ne').symm

variable [Fintype V]

/-- A convex closed constraint valid for all scalar inputs also holds for
the vector of Lp distance powers on an arbitrary probability space. -/
theorem input_closed_convex [IsProbabilityMeasure μ] (hp : 0 < p)
    (F : V → Lp ℝ (ENNReal.ofReal p) μ)
    {S : Set (V × V → ℝ)} (hc : Convex ℝ S) (hs : IsClosed S)
    (h : ∀ f : V → ℝ, (fun ij : V × V => |f ij.1 - f ij.2| ^ p) ∈ S) :
    (fun ij : V × V => dist (F ij.1) (F ij.2) ^ p) ∈ S := by
  let G : X → V × V → ℝ := fun x ij => |F ij.1 x - F ij.2 x| ^ p
  have hi (ij : V × V) : Integrable (fun x => G x ij) μ :=
    input_integrable hp _ _
  have hm : ∀ᵐ x ∂μ, G x ∈ S := ae_of_all _ fun x => h (fun i => F i x)
  have he : (∫ x, G x ∂μ) = fun ij : V × V => dist (F ij.1) (F ij.2) ^ p := by
    funext ij
    rw [eval_integral (f := G) hi]
    exact input_integral hp _ _
  rw [← he]
  exact hc.integral_mem hs hm (Integrable.of_eval hi)

end Lewis.Bridge
