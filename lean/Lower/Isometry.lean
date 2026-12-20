import Lower.Defs
import Embed.Input

/-! Embed every finite real coordinate space into real Lp on [0,1].
The common cell length is 1/(card W + 1), so the same construction covers
the empty coordinate set. Each coordinate is rescaled by the inverse p-th
root of that length. -/

noncomputable section
open MeasureTheory Set

namespace Lewis.Bridge

namespace Coordinates

variable {W : Type} [Fintype W]

private def cell {n : ℕ} (i : Fin n) : Set ℝ :=
  Ioc ((i.val : ℝ) / ((n : ℝ) + 1)) (((i.val : ℝ) + 1) / ((n : ℝ) + 1))

private theorem cell_mass {n : ℕ} (i : Fin n) :
    unitMass.real (cell i) = ((n : ℝ) + 1)⁻¹ := by
  have hi : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
  have hs : cell i ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    change (i.val : ℝ) / ((n : ℝ) + 1) < t ∧ t ≤ ((i.val : ℝ) + 1) / ((n : ℝ) + 1) at ht
    exact ⟨(by positivity : 0 ≤ (i.val : ℝ) / ((n : ℝ) + 1)).trans ht.1.le,
      ht.2.trans ((div_le_one (by positivity)).mpr (add_le_add_left hi 1))⟩
  have hm : MeasurableSet (cell i) := measurableSet_Ioc
  rw [measureReal_def, unitMass, Measure.restrict_apply hm, Set.inter_eq_left.mpr hs, cell,
    Real.volume_Ioc, ← sub_div, add_sub_cancel_left, one_div, ENNReal.toReal_ofReal (by positivity)]

private theorem cell_disjoint {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (cell i) (cell j) := by
  have hd (k l : Fin n) (hkl : k < l) : Disjoint (cell k) (cell l) := by
    have hn : k.val + 1 ≤ l.val := Nat.succ_le_of_lt hkl
    have hr : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hn
    exact Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hr (by positivity))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hd i j h
  · exact (hd j i h).symm

private def tiles (I : W → Set ℝ) (v : W → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (I i).indicator (fun _ => v i) t

private theorem tiles_mem (I : W → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (v : W → ℝ) (p : ℝ) : MemLp (tiles I v) (ENNReal.ofReal p) unitMass := by
  exact memLp_finsetSum Finset.univ (f := fun i => (I i).indicator (fun _ => v i))
    (fun i _ => (memLp_const _).indicator (hI i))

private theorem tiles_integral (I : W → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (v : W → ℝ) : (∫ t, tiles I v t ∂unitMass) = ∑ i, unitMass.real (I i) * v i := by
  let F (i : W) := (I i).indicator (fun _ => v i)
  have hi (i : W) : Integrable (F i) unitMass := (integrable_const _).indicator (hI i)
  unfold tiles
  rw [integral_finsetSum Finset.univ (f := F) (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold F
  rw [integral_indicator_const _ (hI i), smul_eq_mul]

private theorem tiles_dist (I : W → Set ℝ) (hD : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    {p : ℝ} (hp : 0 < p) (x y : W → ℝ) (t : ℝ) :
    |tiles I x t - tiles I y t| ^ p = tiles I (fun i => |x i - y i| ^ p) t := by
  by_cases h : ∃ i, t ∈ I i
  · obtain ⟨i, hi⟩ := h
    have he (z : W → ℝ) : tiles I z t = z i := by
      unfold tiles
      rw [Finset.sum_eq_single i]
      · exact Set.indicator_of_mem hi _
      · intro j _ hji
        exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (hD j i hji) hj hi) _
      · exact fun hh => (hh (Finset.mem_univ _)).elim
    rw [he, he, he]
  · push Not at h
    simp [tiles, Set.indicator, h, Real.zero_rpow hp.ne']

theorem realize (I : W → Set ℝ) (hI : ∀ i, MeasurableSet (I i))
    (hD : ∀ i j, i ≠ j → Disjoint (I i) (I j)) {d p : ℝ} (hd : 0 < d)
    (hM : ∀ i, unitMass.real (I i) = d⁻¹) (hp : 1 ≤ p) :
    ∃ J : (W → ℝ) → RealLp p, ∀ x y, dist (J x) (J y) = vec p x y := by
  have hp0 := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let a := d ^ p⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hd _
  have hap : a ^ p = d := Real.rpow_inv_rpow hd.le hp0.ne'
  let v (x : W → ℝ) (i : W) := a * x i
  let J (x : W → ℝ) := (tiles_mem I hI (v x) p).toLp (tiles I (v x))
  have hj (x : W → ℝ) : ⇑(J x) =ᵐ[unitMass] tiles I (v x) :=
    (tiles_mem I hI (v x) p).coeFn_toLp
  refine ⟨J, fun x y => ?_⟩
  have he : dist (J x) (J y) ^ p = ∑ i, |x i - y i| ^ p := by
    calc
      _ = ∫ t, |J x t - J y t| ^ p ∂unitMass := (input_integral hp0 _ _).symm
      _ = ∫ t, tiles I (fun i => |v x i - v y i| ^ p) t ∂unitMass := by
        apply integral_congr_ae
        filter_upwards [hj x, hj y] with t hx hy
        rw [hx, hy, tiles_dist I hD hp0]
      _ = _ := by
        rw [tiles_integral I hI]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold v
        rw [hM, ← mul_sub, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _),
          hap, inv_mul_cancel_left₀ hd.ne']
  rw [vec, ← he, one_div, Real.rpow_rpow_inv dist_nonneg hp0.ne']

end Coordinates

theorem finite_lp {p : ℝ} (hp : 1 ≤ p) (W : Type) [Fintype W] :
    ∃ J : (W → ℝ) → RealLp p, ∀ x y, dist (J x) (J y) = vec p x y := by
  let I (i : W) := Coordinates.cell (Fintype.equivFin W i)
  refine Coordinates.realize I (fun _ => measurableSet_Ioc) ?_
    (show 0 < (Fintype.card W : ℝ) + 1 by positivity)
    (fun _ => Coordinates.cell_mass _) hp
  intro i j hij
  exact Coordinates.cell_disjoint ((Fintype.equivFin W).injective.ne hij)

end Lewis.Bridge
