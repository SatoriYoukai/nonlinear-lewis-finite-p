import Bridge.Defs

/-! Weighted centering and the ordered edge pairing in §6. -/

noncomputable section
namespace Lewis.Bridge

variable {V : Type*} {π : V → ℝ} {B σ : V → V → ℝ} {p q : ℝ}

private theorem center_mean [Fintype V] [Nonempty V]
    (hπ : ∀ i, 0 < π i) (hq : 1 < q) (v : V → ℝ) :
    (∑ i, π i) * |(∑ i, π i * v i) / (∑ i, π i)| ^ q ≤ vert π q v := by
  let m := ∑ i, π i
  have hm : 0 < m := Finset.sum_pos (fun i _ => hπ i) Finset.univ_nonempty
  let w : V → ℝ := fun i => π i / m
  have hw (i : V) : 0 ≤ w i := (div_pos (hπ i) hm).le
  have hw1 : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self hm.ne'
  have hnorm (z : V → ℝ) : (∑ i, w i * z i) = (∑ i, π i * z i) / m := by
    unfold w
    simp only [div_mul_eq_mul_div, Finset.sum_div]
  have ha : |(∑ i, π i * v i) / m| ≤ ∑ i, w i * |v i| := by
    rw [← hnorm v]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hw i)]
  rw [mul_comm]
  refine (le_div_iff₀ hm).mp ?_
  calc
    _ ≤ (∑ i, w i * |v i|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) ha (zero_le_one.trans hq.le)
    _ ≤ ∑ i, w i * |v i| ^ q := Real.rpow_arith_mean_le_arith_mean_rpow
      Finset.univ w (fun i => |v i|) (fun i _ => hw i) hw1 (fun i _ => abs_nonneg _) hq.le
    _ = _ := hnorm (fun i => |v i| ^ q)

private theorem center_pair (hq : 1 < q) (x y : ℝ) :
    |x - y| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|x| ^ q + |y| ^ q) := by
  have hxy : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  refine (Real.rpow_le_rpow (abs_nonneg _) hxy (zero_le_one.trans hq.le)).trans ?_
  simpa [Fin.sum_univ_two] using
    Real.rpow_sum_le_const_mul_sum_rpow Finset.univ ![x, y] hq.le

theorem center_le [Fintype V] [Nonempty V] (hπ : ∀ i, 0 < π i) (hq : 1 < q)
    (v : V → ℝ) :
    vert π q (fun i => v i - (∑ j, π j * v j) / (∑ j, π j)) ≤ 2 ^ q * vert π q v := by
  let a := (∑ j, π j * v j) / (∑ j, π j)
  have hm : (∑ j, π j) * |a| ^ q ≤ vert π q v := center_mean hπ hq v
  calc
    _ ≤ ∑ i, (2 : ℝ) ^ (q - 1) * (π i * |v i| ^ q + π i * |a| ^ q) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change π i * |v i - a| ^ q ≤ _
      linarith only [mul_le_mul_of_nonneg_left (center_pair hq (v i) a) (hπ i).le]
    _ = 2 ^ (q - 1) * (vert π q v + (∑ i, π i) * |a| ^ q) := by
      simp only [vert, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ 2 ^ (q - 1) * (vert π q v + vert π q v) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
      ring

/-- Split the edge measure between the two functions using conjugate powers. -/
private def edgeFactor (B σ : V → V → ℝ) (p : ℝ) (f : V → ℝ) (ij : V × V) : ℝ :=
  (B ij.1 ij.2 * σ ij.1 ij.2 ^ 2) ^ p⁻¹ * ((f ij.1 - f ij.2) / σ ij.1 ij.2)

private theorem edgeFactor_pow [Fintype V] (hb : ∀ i j, 0 ≤ B i j) (σ : V → V → ℝ)
    (hp : p ≠ 0) (f : V → ℝ) :
    (∑ ij, |edgeFactor B σ p f ij| ^ p) = edge B σ p f := by
  rw [Fintype.sum_prod_type]
  unfold edge
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw := mul_nonneg (hb i j) (sq_nonneg (σ i j))
  simp only [edgeFactor, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw p⁻¹),
    Real.mul_rpow (Real.rpow_nonneg hw p⁻¹) (abs_nonneg _), Real.rpow_inv_rpow hw hp]

theorem edge_holder [Fintype V] (hb : ∀ i j, 0 ≤ B i j) (hσ : Valid B σ)
    (hpq : Real.HolderConjugate p q) (f g : V → ℝ) :
    (∑ i, ∑ j, B i j * (f i - f j) * (g i - g j)) ≤
      (edge B σ p f) ^ (1 / p) * (edge B σ q g) ^ (1 / q) := by
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ
    (edgeFactor B σ p f) (edgeFactor B σ q g) hpq
  rw [edgeFactor_pow hb σ hpq.ne_zero, edgeFactor_pow hb σ hpq.symm.ne_zero,
    Fintype.sum_prod_type] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw := mul_nonneg (hb i j) (sq_nonneg (σ i j))
  simp only [edgeFactor]
  rw [mul_mul_mul_comm ((B i j * σ i j ^ 2) ^ p⁻¹),
    ← Real.rpow_add_of_nonneg hw hpq.inv_pos.le hpq.symm.inv_pos.le,
    hpq.inv_add_inv_eq_one, Real.rpow_one]
  rcases (hb i j).eq_or_lt with hz | hpos
  · simp [← hz]
  · field_simp [(hσ i j hpos).ne']

end Lewis.Bridge

