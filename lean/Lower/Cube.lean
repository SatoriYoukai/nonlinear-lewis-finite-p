import Lower.CubeEnergy

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

private def cubePoint {k : ℕ} (x : BoolCube k) (i : Fin k) : ℝ := if x i then 1 else 0

private theorem cubePoint_injective (k : ℕ) : Function.Injective (@cubePoint k) := by
  intro x y h
  funext i
  have he := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp [cubePoint, hx, hy] at he ⊢

private theorem cubePoint_edge {k : ℕ} {p : ℝ} (hp : 0 < p) (x : BoolCube k) (i : Fin k) :
    vec p (cubePoint x) (cubePoint (cubeFlip x i)) = 1 := by
  have hterm (j : Fin k) :
      |cubePoint x j - cubePoint (cubeFlip x i) j| ^ p = if j = i then 1 else 0 := by
    by_cases hj : j = i
    · subst j
      cases hx : x i <;> simp [cubePoint, cubeFlip, hx]
    · simp [cubePoint, cubeFlip, hj, Real.zero_rpow hp.ne']
  simp only [vec, hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.one_rpow]

private theorem cubePoint_opposite {k : ℕ} (p : ℝ) (x : BoolCube k) :
    vec p (cubePoint x) (cubePoint (cubeOpp x)) = (k : ℝ) ^ (1 / p) := by
  have hterm (i : Fin k) : |cubePoint x i - cubePoint (cubeOpp x) i| ^ p = 1 := by
    cases hx : x i <;> simp [cubePoint, cubeOpp, hx]
  simp only [vec, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private theorem cube_power_factor {d p : ℝ} (hd : 0 < d) (hp : 0 < p) (hp' : p ≤ 2) :
    d * (d ^ |1 / 2 - 1 / p|)^2 = (d ^ (1 / p))^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hp hp'))]
  calc
    _ = d ^ (1 : ℝ) * d ^ (-(1 / 2 - 1 / p) * (↑(2 : ℕ) : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_mul_natCast hd.le]
    _ = d ^ ((1 / p) * (↑(2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hd]
      congr 1
      ring
    _ = _ := Real.rpow_mul_natCast hd.le _ _

/-- The Hamming cube gives the matching lower power for exponents between one and two. -/
theorem cube {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) (k : ℕ) (hk : 0 < k) :
    Hard p (2^k) ((k : ℝ) ^ |1 / 2 - 1 / p|) := by
  classical
  let e : BoolCube k ↪ (Fin k → ℝ) := ⟨cubePoint, cubePoint_injective k⟩
  let s := Finset.univ.map e
  have hcard : s.card = 2^k := by
    simp only [s, Finset.card_map, Finset.card_univ, cube_card]
  have hmem (x : BoolCube k) : cubePoint x ∈ s :=
    Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
  refine ⟨Fin k, inferInstance, s, ?_, hcard.le, ?_⟩
  · rw [hcard]
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)
  intro J L hL hJ
  have hp0 := zero_lt_one.trans_le hp
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  let f (x : BoolCube k) := J (cubePoint x)
  have hedge (x : BoolCube k) (i : Fin k) : dist (f x) (f (cubeFlip x i))^2 ≤ L^2 := by
    have he := (hJ (cubePoint x) (hmem x) (cubePoint (cubeFlip x i)) (hmem _)).2
    rw [cubePoint_edge hp0, mul_one] at he
    exact pow_le_pow_left₀ dist_nonneg he 2
  have hdiag (x : BoolCube k) :
      ((k : ℝ) ^ (1 / p))^2 ≤ dist (f x) (f (cubeOpp x))^2 := by
    have he := (hJ (cubePoint x) (hmem x) (cubePoint (cubeOpp x)) (hmem _)).1
    rw [cubePoint_opposite] at he
    exact pow_le_pow_left₀ (Real.rpow_nonneg hk0.le _) he 2
  have hlower : (2 : ℝ)^k * ((k : ℝ) ^ (1 / p))^2 ≤
      ∑ x : BoolCube k, dist (f x) (f (cubeOpp x))^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, cube_card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat] using
      (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hdiag x))
  have henergy : ((k : ℝ) ^ (1 / p))^2 ≤ (k : ℝ) * L^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mp
    simpa only [mul_assoc] using hlower.trans (cube_antipodal_sum k f (L^2) hedge)
  rw [← cube_power_factor hk0 hp0 hp'] at henergy
  exact (sq_le_sq₀ (Real.rpow_nonneg hk0.le _) (zero_le_one.trans hL)).mp
    ((mul_le_mul_iff_right₀ hk0).mp henergy)

end Lewis.Bridge
