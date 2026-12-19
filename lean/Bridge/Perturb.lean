import Bridge.Geometry

/-! Closure of the comparison under vanishing perturbations of points and edge weights. -/

open Filter Topology

namespace Lewis.Bridge

variable {V W : Type*} [Fintype V] [Fintype W] {p : ℝ}

/-- Add t to every off-diagonal B-weight and append the coordinates t eᵢ to
each point. Both energies are continuous at zero, including at coincident points. -/
theorem perturb (hp : 1 < p) (A : ℝ)
    (hc : ∀ {B D : V → V → ℝ}, Graph B D → ∀ (F : W ⊕ V → V → ℝ),
      Function.Injective (fun i k => F k i) →
        mass D (distP p F) ≤ A * mass B (distP p F))
    {B D : V → V → ℝ} (hb : ∀ i j, 0 ≤ B i j) (hs : ∀ i j, B i j = B j i)
    (hb0 : ∀ i, B i i = 0) (hd : ∀ i j, 0 ≤ D i j) (hds : ∀ i j, D i j = D j i)
    (hd0 : ∀ i, D i i = 0) (hdom : Dominates B D) (F : W → V → ℝ) :
    mass D (distP p F) ≤ A * mass B (distP p F) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  let C : ℝ → V → V → ℝ := fun t i j => B i j + (if i = j then 0 else t)
  let G : ℝ → W ⊕ V → V → ℝ :=
    fun t => Sum.elim F (fun k i => if k = i then t else 0)
  have hgraph (t : ℝ) (ht : 0 < t) : Graph (C t) D := by
    have hle (i j : V) : B i j ≤ C t i j := by
      apply le_add_of_nonneg_right
      split
      · exact le_rfl
      · exact ht.le
    refine ⟨fun i j => (hb i j).trans (hle i j), ?_, ?_, ?_, hd, hds, hd0, ?_⟩
    · intro i j hij
      simp only [C, if_neg hij]
      exact add_pos_of_nonneg_of_pos (hb i j) ht
    · intro i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp only [C, if_neg hij, if_neg (Ne.symm hij), hs i j]
    · intro i
      simp [C, hb0]
    · intro f
      refine (hdom f).trans ?_
      unfold energy
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hle i j) (sq_nonneg _)
  have hinj (t : ℝ) (ht : 0 < t) : Function.Injective (fun i k => G t k i) := by
    intro i j h
    by_contra hij
    have he := congrFun h (Sum.inr i)
    change (if i = i then t else 0) = (if i = j then t else 0) at he
    rw [if_pos rfl, if_neg hij] at he
    exact ht.ne' he
  have hC (i j : V) : Continuous (fun t => C t i j) := by
    by_cases hij : i = j
    · simp only [C, if_pos hij]
      exact continuous_const
    · simp only [C, if_neg hij]
      exact continuous_const.add continuous_id
  have hG (k : W ⊕ V) (i : V) : Continuous (fun t => G t k i) := by
    cases k with
    | inl k => exact continuous_const
    | inr k =>
      by_cases hki : k = i
      · simp only [G, Sum.elim_inr, if_pos hki]
        exact continuous_id
      · simp only [G, Sum.elim_inr, if_neg hki]
        exact continuous_const
  have hdist (i j : V) : Continuous (fun t => distP p (G t) i j) := by
    unfold distP
    refine Continuous.rpow_const ?_ (fun _ => Or.inr (div_nonneg zero_le_one hp0.le))
    exact continuous_finsetSum _ fun k _ =>
      ((hG k i).sub (hG k j)).abs.rpow_const (fun _ => Or.inr hp0.le)
  have hmass (E : ℝ → V → V → ℝ) (he : ∀ i j, Continuous (fun t => E t i j)) :
      Continuous (fun t => mass (E t) (distP p (G t))) := by
    unfold mass
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (he i j).mul ((hdist i j).pow 2)
  have hl : Continuous (fun t => mass D (distP p (G t))) :=
    hmass (fun _ => D) (fun _ _ => continuous_const)
  have hr : Continuous (fun t => A * mass (C t) (distP p (G t))) :=
    continuous_const.mul (hmass C hC)
  have hlim : mass D (distP p (G 0)) ≤ A * mass (C 0) (distP p (G 0)) := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hl.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hc (hgraph t ht) (G t) (hinj t ht)
  have hC0 : C 0 = B := by
    funext i j
    simp [C]
  have hG0 : distP p (G 0) = distP p F := by
    funext i j
    simp [distP, G, Fintype.sum_sum_type, Real.zero_rpow hp0.ne']
  rwa [hC0, hG0] at hlim

end Lewis.Bridge
