import Lewis.Obstacle

/-! Derivation of the obstacle certificate by finite-dimensional minimization.
All operator hypotheses needed of the square root are collected in
`ObstacleOperator`. The order condition implies positive semidefiniteness. -/

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]

def obsPair (π a b : V → ℝ) : ℝ := ∑ i, π i * a i * b i

structure ObstacleOperator (B : V → V → ℝ) (π : V → ℝ)
    (H : (V → ℝ) →ₗ[ℝ] (V → ℝ)) : Prop where
  symm : ∀ a b, obsPair π a (H b) = obsPair π b (H a)
  ordered : ∀ a b, (∀ i j, 0 ≤ (a i - a j) * (b i - b j)) → 0 ≤ obsPair π a (H b)
  square : ∀ g, energy B g = 2 * ∑ i, π i * (H g i) ^ 2

variable {B : V → V → ℝ} {π : V → ℝ} {H : (V → ℝ) →ₗ[ℝ] (V → ℝ)}

private def obsCost (π : V → ℝ) (H : (V → ℝ) →ₗ[ℝ] (V → ℝ))
    (f : V → ℝ) (t : ℝ) (u : V → ℝ) : ℝ :=
  obsPair π (f - u) (H (f - u)) + 2 * t * ∑ i, π i * |u i|

private lemma obsMin (hπ : ∀ i, 0 < π i) (hH : ObstacleOperator B π H)
    (f : V → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ u, ∀ v, obsCost π H f t u ≤ obsCost π H f t v := by
  classical
  let F := obsCost π H f t
  have hc : Continuous F := by
    unfold F obsCost obsPair
    have hsub : Continuous (fun u : V → ℝ => f - u) := continuous_const.sub continuous_id
    refine Continuous.add (continuous_finsetSum _ fun i _ => ?_)
      (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
    · exact (continuous_const.mul ((continuous_apply i).comp hsub)).mul
        ((continuous_apply i).comp (H.continuous_of_finiteDimensional.comp hsub))
    · exact continuous_const.mul (continuous_apply i).abs
  let r : V → ℝ := fun i => F 0 / (2 * t * π i)
  have hbox (v : V → ℝ) (hle : F v ≤ F 0) : v ∈ Set.Icc (-r) r := by
    have hq := hH.ordered (f - v) (f - v) (fun _ _ => mul_self_nonneg _)
    have hcoord (i : V) : |v i| ≤ r i := by
      have hterm : π i * |v i| ≤ ∑ j, π j * |v j| :=
        Finset.single_le_sum (f := fun j => π j * |v j|)
          (fun j _ => mul_nonneg (hπ j).le (abs_nonneg _)) (Finset.mem_univ i)
      refine (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ht) (hπ i))).mpr ?_
      change obsPair π (f - v) (H (f - v)) + 2 * t * (∑ j, π j * |v j|) ≤ F 0 at hle
      linarith only [hle, hq, mul_le_mul_of_nonneg_left hterm
        (show 0 ≤ 2 * t by positivity)]
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  have hzero := hbox 0 le_rfl
  obtain ⟨u, _, hu⟩ := (isCompact_Icc : IsCompact (Set.Icc (-r) r)).exists_isMinOn
    ⟨0, hzero⟩ hc.continuousOn
  refine ⟨u, fun v => ?_⟩
  rcases le_total (F v) (F 0) with h | h
  · exact hu (hbox v h)
  · exact (hu hzero).trans h

private lemma obsExpand (hH : ObstacleOperator B π H) (x d : V → ℝ) (s : ℝ) :
    obsPair π (x - s • d) (H (x - s • d)) =
      obsPair π x (H x) - 2 * s * obsPair π d (H x) + s ^ 2 * obsPair π d (H d) := by
  rw [show 2 * s * obsPair π d (H x) =
      s * obsPair π d (H x) + s * obsPair π x (H d) by rw [hH.symm x d]; ring]
  rw [map_sub, map_smul]
  unfold obsPair
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A small positive displacement eliminates the quadratic error. -/
private lemma obsLinear {x q : ℝ}
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → s * x ≤ s ^ 2 * q) : x ≤ 0 := by
  by_contra! hx
  have hp : 0 < |q| + 1 := by positivity
  obtain ⟨s, hs, hlt⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1) (div_pos hx hp))
  have h1 := (lt_min_iff.mp hlt).1
  have h2 := (lt_div_iff₀ hp).mp (lt_min_iff.mp hlt).2
  have h3 := mul_lt_mul_of_pos_left (show q < |q| + 1 by linarith [le_abs_self q]) hs
  have h4 := mul_lt_mul_of_pos_left (h3.trans h2) hs
  linarith only [h s hs h1.le, h4]

private lemma obsAbs {x y s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    |x + s * (y - x)| - |x| ≤ s * (|y| - |x|) := by
  have h := abs_add_le ((1 - s) * x) (s * y)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_pos hs] at h
  rw [show x + s * (y - x) = (1 - s) * x + s * y by ring]
  linarith only [h]

private lemma obsSubgradient (hπ : ∀ i, 0 < π i) (hH : ObstacleOperator B π H)
    {f u : V → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : ∀ v, obsCost π H f t u ≤ obsCost π H f t v) (i : V) (y : ℝ) :
    (y - u i) * H (f - u) i ≤ t * (|y| - |u i|) := by
  classical
  let d : V → ℝ := fun j => if j = i then y - u i else 0
  have hpair : obsPair π d (H (f - u)) = π i * (y - u i) * H (f - u) i := by
    unfold obsPair
    rw [Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hji
      simp [d, hji]
    · simp
  have hpen (s : ℝ) :
      (∑ j, π j * |(u + s • d) j|) - (∑ j, π j * |u j|) =
        π i * (|u i + s * (y - u i)| - |u i|) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [d, mul_sub]
    · intro j _ hji
      simp [d, hji]
    · simp
  have hp : 0 < 2 * π i := mul_pos (by norm_num) (hπ i)
  apply (mul_le_mul_iff_right₀ hp).mp
  apply sub_nonpos.mp
  refine obsLinear (q := obsPair π d (H d)) ?_
  intro s hs hs1
  have hcost := hu (u + s • d)
  unfold obsCost at hcost
  rw [← sub_sub, obsExpand hH, hpair] at hcost
  have hpenle := mul_le_mul_of_nonneg_left
    (obsAbs (x := u i) (y := y) hs hs1) (hπ i).le
  rw [← hpen s] at hpenle
  have hw := mul_le_mul_of_nonneg_left hpenle (show 0 ≤ 2 * t by positivity)
  linarith only [hcost, hw]

private lemma obsBound {b x t : ℝ} (ht : 0 < t)
    (h : ∀ y : ℝ, (y - x) * b ≤ t * (|y| - |x|)) : |b| ≤ t := by
  have hp := mul_le_mul_of_nonneg_left (abs_add_le x 1) ht.le
  have hn := mul_le_mul_of_nonneg_left (abs_add_le x (-1)) ht.le
  rw [abs_one] at hp
  rw [abs_neg, abs_one] at hn
  exact abs_le.mpr ⟨by linarith only [h (x + -1), hn], by linarith only [h (x + 1), hp]⟩

private lemma obsActive {b x t : ℝ} (ht : 0 < t)
    (h : ∀ y : ℝ, (y - x) * b ≤ t * (|y| - |x|)) (hx : x ≠ 0) : |b| = t := by
  have hzero := h 0
  rw [abs_zero] at hzero
  refine (obsBound ht h).antisymm ?_
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hx)).mp
  rw [← abs_mul]
  linarith only [hzero, le_abs_self (x * b)]

theorem obstacle_certificate (hπ : ∀ i, 0 < π i) (hH : ObstacleOperator B π H)
    (f : V → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ u b, ObstacleCert B π f (H f) t u b := by
  obtain ⟨u, hu⟩ := obsMin hπ hH f ht
  have h := obsSubgradient hπ hH ht hu
  refine ⟨u, H (f - u), fun i => obsBound ht (h i), fun i => obsActive ht (h i),
    ?_, hH.square (f - u)⟩
  have hord : ∀ i j, 0 ≤ (H (f - u) i - H (f - u) j) * (u i - u j) := by
    intro i j
    linarith only [h i (u j), h j (u i)]
  have hzero := hH.ordered (H (f - u)) u hord
  refine hzero.trans_eq ?_
  unfold obsPair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, Pi.sub_apply, sub_sub_cancel]

end Lewis

