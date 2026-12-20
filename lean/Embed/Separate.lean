import Embed.SeparateCore
import Embed.SeparateBox
import Embed.Moment
import Embed.Signed

/-! Strict Euclidean distance bounds from the energy comparison. -/

namespace Lewis.Bridge

theorem separate {V : Type} [Fintype V] (d : V → V → ℝ) {C : ℝ} (hC : 0 < C)
    (hp : ∀ i j, i ≠ j → 0 < d i j) (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (hd : Compares d C) :
    ∃ x ∈ momentsCone V 2, x ∈ openBox d C := by
  have ht : (1 : ℝ) < 2 := by norm_num
  refine finite_open_cone (openBox_convex d C) (openBox_open d C) (moment_convex V ht)
    (moment_zero V ht) (moment_smul V ht) ?_
  intro w hw
  exact signed_box d hC hp hs hz hd w (fun f => hw _ (scalar_square_mem f))

end Lewis.Bridge
