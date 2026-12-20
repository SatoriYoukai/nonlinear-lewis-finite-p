import Embed.InputGeneral
import Embed.Moment

/-! Real Lp([0,1]) distance powers lie in the closure of the scalar moment cone. -/

noncomputable section
open MeasureTheory Set

namespace Lewis.Bridge

instance unitMass_probability : IsProbabilityMeasure unitMass := by
  constructor
  simp only [unitMass, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem input_moment {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {V : Type} [Fintype V] (F : V → RealLp p) :
    (fun e : V × V => dist (F e.1) (F e.2) ^ p) ∈ closure (momentsCone V p) := by
  exact input_closed_convex (zero_lt_one.trans hp) F
    (moment_convex V hp).closure isClosed_closure
    (fun f => subset_closure (moment_single V p f))

end Lewis.Bridge
