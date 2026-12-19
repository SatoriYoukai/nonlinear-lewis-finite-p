import Bridge.Defs

/-! Finite graph geometry, positivity and the high-exponent scalar assumption. -/

noncomputable section

namespace Lewis.Bridge

variable {V W : Type*} [Fintype V] [Fintype W]

structure Graph (B D : V → V → ℝ) : Prop where
  bnn : ∀ i j, 0 ≤ B i j
  bpos : ∀ i j, i ≠ j → 0 < B i j
  bsymm : ∀ i j, B i j = B j i
  bzero : ∀ i, B i i = 0
  dnn : ∀ i j, 0 ≤ D i j
  dsymm : ∀ i j, D i j = D j i
  dzero : ∀ i, D i i = 0
  dom : Dominates B D

def lengths (K : ℝ → V → V → ℝ) (i j : V) := Real.sqrt (weight K i j)

/-- Scalar weighted Riesz inequality at exponent r. The constant C bounds
the r-th powers with the ordered-pair convention. This is the sole
unproved analytic estimate used by the comparison in this directory. -/
def HighScalar (V : Type*) [Fintype V] (r C : ℝ) : Prop :=
  ∀ (B D : V → V → ℝ) (π : V → ℝ), Graph B D → (∀ i, 0 < π i) →
  ∀ (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ), (∀ k, 0 ≤ d k) →
    (∀ k i, lap B π (e k) i = d k * e k i) →
  ∀ (R K : ℝ → V → V → ℝ), Flow B π R K →
    Forward D (lengths K) π (rootMap e d) r C

variable {B D : V → V → ℝ} {p : ℝ}

theorem Graph.self (h : Graph B D) : Graph B B :=
  ⟨h.bnn, h.bpos, h.bsymm, h.bzero, h.bnn, h.bsymm, h.bzero, fun _ => le_rfl⟩

theorem mass_nn (hb : ∀ i j, 0 ≤ B i j) (d : V → V → ℝ) : 0 ≤ mass B d :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hb i j) (sq_nonneg _)

theorem moments_nn (hb : ∀ i j, 0 ≤ B i j)
    {σ d : V → V → ℝ} (hs : ∀ i j, 0 ≤ σ i j) (hd : ∀ i j, 0 ≤ d i j) (p : ℝ) :
    0 ≤ moments B σ d p :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hb i j) (sq_nonneg _))
      (Real.rpow_nonneg (div_nonneg (hd i j) (hs i j)) _)

omit [Fintype V] in
theorem dist_nn (F : W → V → ℝ) (i j : V) : 0 ≤ distP p F i j :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

omit [Fintype V] in
theorem dist_symm (F : W → V → ℝ) (i j : V) : distP p F i j = distP p F j i := by
  unfold distP
  simp only [abs_sub_comm (F _ i) (F _ j)]

omit [Fintype V] in
theorem dist_pos (F : W → V → ℝ) (hinj : Function.Injective (fun i k => F k i))
    (i j : V) (hij : i ≠ j) : 0 < distP p F i j := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hinj.ne hij)
  unfold distP
  refine Real.rpow_pos_of_pos ?_ _
  refine Finset.sum_pos'
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    ⟨k, Finset.mem_univ _, Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hk)) _⟩

omit [Fintype V] in
theorem valid_of_offdiag {σ : V → V → ℝ} (zero : ∀ i, B i i = 0)
    (pos : ∀ i j, i ≠ j → 0 < σ i j) : Valid B σ := by
  intro i j hij
  exact pos i j (by intro he; subst j; simp [zero] at hij)

theorem entropy_lengths [Nonempty V] (h : Graph B D)
    {π : V → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ R K, Flow B π R K ∧ Valid D (lengths K) ∧
      2 * mass D (lengths K) ≤ (∑ i, π i) * Real.log (Fintype.card V) := by
  obtain ⟨R, K, hr, hi, hw⟩ := entropy_weights B π h.bnn h.bpos h.bsymm hπ
  refine ⟨R, K, hr, valid_of_offdiag h.dzero
    (fun i j hij => Real.sqrt_pos.mpr (hi i j hij).2), ?_⟩
  have e : mass D (lengths K) = ∑ i, ∑ j, D i j * weight K i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp [h.dzero]
    · rw [lengths, Real.sq_sqrt (hi i j hij).2.le]
  rw [e]
  exact hw D h.dnn h.dom

end Lewis.Bridge
