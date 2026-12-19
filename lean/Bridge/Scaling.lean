import Bridge.Defs

/-! Eliminate the unknown energy in the two scaling inequalities. -/

noncomputable section

namespace Lewis.Bridge

theorem scale_above {X Y L A p : ℝ} (hy : 0 ≤ Y) (hl : 0 ≤ L) (ha : 0 ≤ A)
    (hp : 2 < p)
    (h : X ≤ (A * Y) ^ (2 / p) * (Y * L) ^ (1 - 2 / p)) :
    X ≤ A ^ (2 / p) * L ^ |1 - 2 / p| * Y := by
  have hp0 : 0 < p := by linarith
  have hu : 2 / p < 1 := (div_lt_one hp0).mpr hp
  rw [abs_of_pos (sub_pos.mpr hu)]
  refine h.trans_eq ?_
  rw [Real.mul_rpow ha hy, Real.mul_rpow hy hl]
  have hx : Y ^ (2 / p) * Y ^ (1 - 2 / p) = Y := by
    rw [← Real.rpow_add_of_nonneg hy (by positivity) (sub_nonneg.mpr hu.le),
      show 2 / p + (1 - 2 / p) = (1 : ℝ) by ring, Real.rpow_one]
  calc
    _ = A ^ (2 / p) * L ^ (1 - 2 / p) * (Y ^ (2 / p) * Y ^ (1 - 2 / p)) := by ring
    _ = _ := by rw [hx]

theorem scale_below {X Y L A p : ℝ} (hx : 0 < X) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (ha : 0 ≤ A) (hp0 : 0 < p) (hp : p < 2)
    (h : X ≤ A * (Y ^ (p / 2) * (X * L) ^ (1 - p / 2))) :
    X ≤ A ^ (2 / p) * L ^ |1 - 2 / p| * Y := by
  have hu : 1 < 2 / p := (one_lt_div hp0).mpr hp
  have hr : (p / 2) * (2 / p) = 1 := by field_simp
  have hz : (1 - p / 2) * (2 / p) = |1 - 2 / p| := by
    rw [abs_of_neg (sub_neg.mpr hu), sub_mul, hr]
    ring
  have h' : X ^ (p / 2) ≤ A * (Y ^ (p / 2) * L ^ (1 - p / 2)) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx (1 - p / 2))
    rw [← Real.rpow_add hx, show p / 2 + (1 - p / 2) = (1 : ℝ) by ring, Real.rpow_one]
    refine h.trans_eq ?_
    rw [Real.mul_rpow hx.le hl]
    ring
  have h'' := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) h' (show 0 ≤ 2 / p by positivity)
  rw [← Real.rpow_mul hx.le, hr, Real.rpow_one,
    Real.mul_rpow ha (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hy, hr, Real.rpow_one, ← Real.rpow_mul hl, hz] at h''
  exact h''.trans_eq (by ring)

end Lewis.Bridge
