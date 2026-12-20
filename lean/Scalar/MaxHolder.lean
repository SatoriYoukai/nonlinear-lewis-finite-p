import Bridge.Defs

noncomputable section
namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {μ : V → ℝ} {p q C : ℝ}

private theorem max_factor (hμ : ∀ i, 0 ≤ μ i) (hp : p ≠ 0) (f : V → ℝ) :
    (∑ i, |μ i ^ p⁻¹ * f i| ^ p) = vert μ p f := by
  unfold vert
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hμ i) p⁻¹),
    Real.mul_rpow (Real.rpow_nonneg (hμ i) p⁻¹) (abs_nonneg _), Real.rpow_inv_rpow (hμ i) hp]

theorem max_holder (hμ : ∀ i, 0 ≤ μ i) (hpq : Real.HolderConjugate p q) (f g : V → ℝ) :
    (∑ i, μ i * f i * g i) ≤ vert μ p f ^ (1 / p) * vert μ q g ^ (1 / q) := by
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun i => μ i ^ p⁻¹ * f i) (fun i => μ i ^ q⁻¹ * g i) hpq
  rw [max_factor hμ hpq.ne_zero f, max_factor hμ hpq.symm.ne_zero g] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm (μ i ^ p⁻¹), ← Real.rpow_add_of_nonneg (hμ i)
    hpq.inv_pos.le hpq.symm.inv_pos.le, hpq.inv_add_inv_eq_one, Real.rpow_one, mul_assoc]

private theorem max_cancel (hpq : Real.HolderConjugate p q) {D Y E : ℝ}
    (hd : 0 ≤ D) (hy : 0 ≤ Y) (he : 0 ≤ E)
    (h : Y ≤ D * E ^ (1 / p) * Y ^ (1 / q)) : Y ≤ D ^ p * E := by
  simp only [one_div] at h
  rcases hy.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have hm : Y ^ p⁻¹ ≤ D * E ^ p⁻¹ := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz q⁻¹)
    rwa [← Real.rpow_add hz, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hy _) hm hpq.pos.le
  rwa [Real.rpow_inv_rpow hy hpq.ne_zero, Real.mul_rpow hd (Real.rpow_nonneg he _),
    Real.rpow_inv_rpow he hpq.ne_zero] at hr

/-- Abstract duality for the three terms in the stopping budget. -/
theorem max_dual_bound (hμ : ∀ i, 0 ≤ μ i) (hpq : Real.HolderConjugate p q)
    (hc : 0 < C) (A T : V → ℝ) (ht : ∀ i, 0 ≤ T i)
    (hb : ∀ v : V → ℝ, ∃ M N : V → ℝ,
      vert μ q M ≤ C * vert μ q v ∧ vert μ q N ≤ C * vert μ q v ∧
      (∑ i, μ i * T i * v i) ≤ ∑ i, μ i * A i * (v i + 2 * M i + N i)) :
    vert μ p T ≤ (1 + 3 * C ^ (1 / q)) ^ p * vert μ p A := by
  let v : V → ℝ := fun i => T i ^ (p - 1)
  have hv : vert μ q v = vert μ p T := by
    unfold vert
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v
    rw [abs_of_nonneg (Real.rpow_nonneg (ht i) _), ← Real.rpow_mul (ht i),
      hpq.sub_one_mul_conj, abs_of_nonneg (ht i)]
  have he : vert μ p T = ∑ i, μ i * T i * v i := by
    unfold vert
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr := Real.rpow_add_of_nonneg (ht i) zero_le_one hpq.sub_one_pos.le
    rw [Real.rpow_one, show (1 : ℝ) + (p - 1) = p by ring] at hr
    unfold v
    rw [abs_of_nonneg (ht i), hr, mul_assoc]
  have hn (r : ℝ) (f : V → ℝ) : 0 ≤ vert μ r f :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨M, N, hm, hn', hpair⟩ := hb v
  have haux (F : V → ℝ) (hf : vert μ q F ≤ C * vert μ q v) :
      (∑ i, μ i * A i * F i) ≤
        vert μ p A ^ (1 / p) * (C ^ (1 / q) * vert μ p T ^ (1 / q)) := by
    rw [← hv, ← Real.mul_rpow hc.le (hn q v)]
    exact (max_holder hμ hpq A F).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hn q F) hf (one_div_nonneg.mpr hpq.symm.pos.le))
      (Real.rpow_nonneg (hn p A) _))
  have hv' := max_holder hμ hpq A v
  rw [hv] at hv'
  refine max_cancel hpq (by positivity) (hn p T) (hn p A) ?_
  refine he.le.trans (hpair.trans ?_)
  have hsplit (i : V) : μ i * A i * (v i + 2 * M i + N i) =
      μ i * A i * v i + 2 * (μ i * A i * M i) + μ i * A i * N i := by ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hv', haux M hm, haux N hn']

end Lewis.Bridge
