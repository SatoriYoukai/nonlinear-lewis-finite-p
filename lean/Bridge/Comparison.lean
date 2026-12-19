import Bridge.Geometry
import Bridge.Dual
import Bridge.Moments
import Bridge.Vector
import Bridge.Scaling

/-!
# Two-sided transfer from the scalar Riesz estimate

All scalar inequalities are applied with the same graph square root.
The norms of scalar vertex functions cancel before the moment comparison.
The powers of the logarithm come from the single entropy estimate.
-/

noncomputable section
namespace Lewis.Bridge

variable {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V]
variable {B D : V → V → ℝ} {C p q : ℝ}

def bigCost (p q C : ℝ) := C * dualCost p q (4 / (q-1))
def smallCost (p q C : ℝ) := 4 / (p-1) * dualCost p q C

private theorem log_nn (V : Type*) [Fintype V] [Nonempty V] :
    0 ≤ Real.log (Fintype.card V) :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := V))

theorem above (h : Graph B D) (hpq : Real.HolderConjugate p q) (hp : 2 < p)
    (hc : 0 < C) (hi : HighScalar V p C)
    (F : W → V → ℝ) (hinj : Function.Injective (fun i k => F k i)) :
    mass D (distP p F) ≤ (bigCost p q C) ^ (2 / p) *
      Real.log (Fintype.card V) ^ |1 - 2 / p| * mass B (distP p F) := by
  let d := distP p F
  let π (i : V) := ∑ j, B i j * d i j ^ 2
  have hd (i j : V) : 0 ≤ d i j := dist_nn F i j
  have hd' : Valid B d := valid_of_offdiag h.bzero (dist_pos F hinj)
  have hπ (i : V) : 0 < π i := by
    obtain ⟨j, hij⟩ := exists_ne i
    unfold π
    refine Finset.sum_pos' (fun k _ => mul_nonneg (h.bnn i k) (sq_nonneg _))
      ⟨j, Finset.mem_univ _, ?_⟩
    exact mul_pos (h.bpos i j hij.symm) (pow_pos (dist_pos F hinj i j hij.symm) _)
  have hq : q < 2 := by
    rw [hpq.conjugate_eq, div_lt_iff₀ hpq.sub_one_pos]
    linarith
  obtain ⟨e, a, ha, he, _, hH, hl⟩ := small_exponent B π h.bnn h.bpos h.bsymm hπ
  obtain ⟨R, K, hr, hw, hmass⟩ := entropy_lengths h hπ
  let σ := lengths K
  have hs (i j : V) : 0 ≤ σ i j := Real.sqrt_nonneg _
  have cs : 0 < 4 / (q - 1) := div_pos (by norm_num) hpq.symm.sub_one_pos
  have low : Forward B d π (rootMap e a) q (4 / (q-1)) :=
    hl B d h.bnn h.bsymm hd' (dist_symm F) h.self.dom (fun _ => le_rfl) q hpq.symm.lt hq
  have rev := duality hH h.bnn h.bpos hπ hd' hpq cs low
  have high := hi B D π h hπ e a ha he R K hr
  have bound := transfer high rev hs hd hpq.pos hc.le F
  rw [moments_self B _ hpq.pos] at bound
  have budget : mass D σ ≤ mass B d * Real.log (Fintype.card V) := by
    change 2 * mass D σ ≤ mass B d * Real.log (Fintype.card V) at hmass
    linarith only [hmass, mass_nn h.dnn σ]
  have cc : 0 ≤ bigCost p q C := by
    unfold bigCost dualCost
    positivity
  refine scale_above (mass_nn h.bnn d) (log_nn V) cc hp ?_
  have hh := moment_interp h.dnn hw hs hd (by norm_num : (0 : ℝ) < 2) hp
  rw [moments_two h.dnn hw hs hd] at hh
  have hu : 0 ≤ 1 - 2 / p := sub_nonneg.mpr ((div_le_one hpq.pos).mpr hp.le)
  exact hh.trans (mul_le_mul
    (Real.rpow_le_rpow (moments_nn h.dnn hs hd p) bound (by positivity))
    (Real.rpow_le_rpow (mass_nn h.dnn σ) budget hu)
    (Real.rpow_nonneg (mass_nn h.dnn σ) _)
    (Real.rpow_nonneg (mul_nonneg cc (mass_nn h.bnn d)) _))

theorem below (h : Graph B D) (hpq : Real.HolderConjugate p q) (hp : p < 2)
    (hc : 0 < C) (hi : HighScalar V q C)
    (F : W → V → ℝ) (hinj : Function.Injective (fun i k => F k i)) :
    mass D (distP p F) ≤ (smallCost p q C) ^ (2 / p) *
      Real.log (Fintype.card V) ^ |1 - 2 / p| * mass B (distP p F) := by
  let d := distP p F
  have hd (i j : V) : 0 ≤ d i j := dist_nn F i j
  have hd' : Valid D d := valid_of_offdiag h.dzero (dist_pos F hinj)
  have cs : 0 < 4 / (p - 1) := div_pos (by norm_num) hpq.sub_one_pos
  have cc : 0 ≤ smallCost p q C := by
    unfold smallCost dualCost
    positivity
  rcases (mass_nn h.dnn d).eq_or_lt with hx | hx
  · exact hx.symm.le.trans (mul_nonneg (mul_nonneg (Real.rpow_nonneg cc _)
      (Real.rpow_nonneg (log_nn V) _)) (mass_nn h.bnn d))
  let π (i : V) := (∑ j, D i j * d i j ^ 2) + mass D d / Fintype.card V
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hπ (i : V) : 0 < π i :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ => mul_nonneg (h.dnn i j) (sq_nonneg _)) (div_pos hx hn)
  have hrow (i : V) : (∑ j, D i j * d i j ^ 2) ≤ π i :=
    le_add_of_nonneg_right (div_pos hx hn).le
  have hsum : ∑ i, π i = 2 * mass D d := by
    unfold π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne', two_mul]
    rfl
  obtain ⟨e, a, ha, he, _, hH, hl⟩ := small_exponent B π h.bnn h.bpos h.bsymm hπ
  obtain ⟨R, K, hr, hw, hmass⟩ := entropy_lengths h.self hπ
  let σ := lengths K
  have hs (i j : V) : 0 ≤ σ i j := Real.sqrt_nonneg _
  have high := hi B B π h.self hπ e a ha he R K hr
  have rev := duality hH h.bnn h.bpos hπ hw hpq hc high
  have low : Forward D d π (rootMap e a) p (4 / (p-1)) :=
    hl D d h.dnn h.dsymm hd' (dist_symm F) h.dom hrow p hpq.lt hp
  have bound := transfer low rev hd hs hpq.pos cs.le F
  rw [moments_self D _ hpq.pos] at bound
  have budget : mass B σ ≤ mass D d * Real.log (Fintype.card V) := by
    rw [hsum, mul_assoc] at hmass
    exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hmass
  refine scale_below hx (mass_nn h.bnn d) (log_nn V) cc hpq.pos hp ?_
  have hh := moment_interp h.bnn hw hs hd hpq.pos hp
  rw [moments_two h.bnn hw hs hd] at hh
  refine bound.trans (mul_le_mul_of_nonneg_left (hh.trans ?_) cc)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mass_nn h.bnn σ) budget (by linarith))
    (Real.rpow_nonneg (mass_nn h.bnn d) _)

end Lewis.Bridge
