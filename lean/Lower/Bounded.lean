import Lower.Defs

/-!
A dimension-dependent upper bound keeps the distortion supremum bounded
at p = 1, allowing the lower bound there without any endpoint theorem.
-/

noncomputable section
namespace Lewis.Bridge

theorem frechet {p : ℝ} (hp : 1 ≤ p) (s : Finset (RealLp p)) (hs : 2 ≤ s.card)
    {n : ℕ} (hn : s.card ≤ n) : Real.sqrt n ∈ admissible s := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let F (x : s) : s → ℝ := fun z => dist (x : RealLp p) (z : RealLp p)
  obtain ⟨J, hJ⟩ := euclidean s
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨by simpa using Real.sqrt_le_sqrt hn1, fun x => J (F x), ?_⟩
  intro x y
  let d := dist (x : RealLp p) (y : RealLp p)
  have hd : 0 ≤ d := dist_nonneg
  constructor
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hJ]
    have hx := Finset.single_le_sum (f := fun i => (F x i - F y i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ y)
    simpa only [F, dist_self, sub_zero] using hx
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [hJ, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      _ ≤ ∑ _ : s, d^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hd).mpr (abs_dist_sub_le _ _ _)
      _ = s.card * d^2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (s.card:ℝ) ≤ n) (sq_nonneg d)

theorem distortion_bounded {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    BddAbove (distortionSet p n) := by
  refine ⟨Real.sqrt n, ?_⟩
  rintro _ ⟨s, hs, hn, rfl⟩
  exact csInf_le (show BddBelow (admissible s) from ⟨1, fun _ h => h.1⟩) (frechet hp s hs hn)

theorem witness_le {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (s : Finset (RealLp p))
    (hs : 2 ≤ s.card) (hn : s.card ≤ n) {D : ℝ} (h : ∀ L ∈ admissible s, D ≤ L) :
    D ≤ c₂n p n := by
  have hc : D ≤ c₂ s := le_csInf ⟨_, frechet hp s hs hn⟩ h
  exact hc.trans (le_csSup (distortion_bounded hp n) ⟨s, hs, hn, rfl⟩)

theorem one_le_distortion {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ c₂n p n := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let v : RealLp p := MeasureTheory.Lp.const (ENNReal.ofReal p) unitMass (1:ℝ)
  have h0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have he : ‖v‖ = 1 := by
    unfold v
    rw [MeasureTheory.Lp.norm_const' _ _ _ h0 ENNReal.ofReal_ne_top]
    simp
  have hv : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  let s : Finset (RealLp p) := {v, 0}
  have hs : s.card = 2 := Finset.card_pair hv
  exact witness_le hp s hs.ge (hs.le.trans hn) (fun _ h => h.1)

end Lewis.Bridge
