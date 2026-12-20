import Scalar.MaxAlgebra

/-! A single mean value theorem transfers a common maximal bound for
the squared kernels to the resolvent. The scale selected by the theorem
is shared by all vertices, although the original times can vary. -/

noncomputable section

namespace Lewis.Bridge

variable {V : Type*} [Fintype V] {B : V → V → ℝ} {π : V → ℝ}
    {R K : ℝ → V → V → ℝ}

private theorem scaled_deriv (hf : Flow B π R K) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (i j : V) :
    HasDerivAt (fun z => z * R (z * s) i j) (K (u * s) i j) u := by
  have hd : HasDerivAt (fun z => R (z * s) i j)
      (-lap B π (fun k => K (u * s) k j) i * s) u :=
    (hf.diffR (u * s) (mul_pos hu hs) i j).comp_of_eq u (hasDerivAt_mul_const s) rfl
  have he : K (u * s) i j =
      1 * R (u * s) i j + u * (-lap B π (fun k => K (u * s) k j) i * s) := by
    linarith only [hf.flux (u * s) (mul_pos hu hs) i j]
  rw [he]
  exact (hasDerivAt_id' u).fun_mul hd

theorem unsquare_mean (hf : Flow B π R K) (c s h : V → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, (∑ i, c i * rowMap (R (s i)) h i) =
      ∑ i, c i * rowMap (K (u * s i)) h i := by
  let F (z : ℝ) := ∑ i, c i * ∑ j, z * R (z * s i) i j * h j
  let G (z : ℝ) := ∑ i, c i * rowMap (K (z * s i)) h i
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    unfold F
    refine tendsto_finsetSum _ fun i _ => continuousAt_const.mul ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hc : ContinuousAt (fun y => y * s i) z := continuousAt_id.mul continuousAt_const
    have hr : ContinuousAt (fun y => R (y * s i) i j) z :=
      (hf.contR (z * s i) (mul_nonneg hz.1 (hs i).le) i j).comp_of_eq hc rfl
    exact (continuousAt_id.mul hr).mul continuousAt_const
  have hdiff : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (G z) z := by
    intro z hz
    unfold F G rowMap
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (c i) ?_
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (scaled_deriv hf (hs i) hz.1 i j).mul_const (h j)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hcont hdiff
  exact ⟨u, hu, by simpa [F, G, rowMap] using he.symm⟩

omit [Fintype V] in
private theorem max_choice (f : ℕ → V → ℝ) (n : ℕ) :
    ∃ k : V → ℕ, (∀ i, k i ≤ n) ∧ ∀ j ≤ n, ∀ i, f j i ≤ f (k i) i := by
  have hm (i : V) : ∃ k ≤ n, ∀ j ≤ n, f j i ≤ f k i := by
    obtain ⟨k, hk, hmax⟩ := (Finset.range (n + 1)).exists_max_image
      (fun j => f j i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk),
      fun j hj => hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  choose k hk hmax using hm
  exact ⟨k, hk, fun j hj i => hmax i j hj⟩

theorem unsquare {a C : ℝ} (ha : 1 < a)
    (hπ : ∀ i, 0 < π i) (hf : Flow B π R K) (t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (n : ℕ)
    (hK : ∀ u : ℝ, 0 < u → ∀ h : V → ℝ, ∃ M : V → ℝ,
      (∀ j ≤ n, ∀ x, |rowMap (K (u * t j)) h x| ≤ M x) ∧ vert π a M ≤ C * vert π a h) :
    ∀ h : V → ℝ, ∃ M : V → ℝ,
      (∀ j ≤ n, ∀ x, |rowMap (R (t j)) h x| ≤ M x) ∧ vert π a M ≤ C * vert π a h := by
  intro h
  let v := fun x => |h x|
  obtain ⟨k, hk, hmax⟩ := max_choice (fun j => rowMap (R (t j)) v) n
  let s := fun i => t (k i)
  let M := fun i => rowMap (R (s i)) v i
  have hs (i : V) : 0 < s i := ht (k i)
  have hm (i : V) : 0 ≤ M i := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hf.posR (s i) (hs i) i j).le (abs_nonneg _)
  refine ⟨M, ?_, ?_⟩
  · intro j hj i
    refine le_trans ?_ (hmax j hj i)
    unfold rowMap
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [abs_mul, abs_of_pos (hf.posR (t j) (ht j) i l)]
  let c := fun i => π i * M i ^ (a - 1)
  have hc (i : V) : 0 ≤ c i := mul_nonneg (hπ i).le (Real.rpow_nonneg (hm i) _)
  obtain ⟨u, hu, he⟩ := unsquare_mean hf c s v hs
  obtain ⟨N, hN, hv⟩ := hK u hu.1 v
  have hn (i : V) : rowMap (K (u * s i)) v i ≤ N i :=
    (le_abs_self _).trans (hN (k i) (hk i) i)
  have hn0 (i : V) : 0 ≤ N i := (abs_nonneg _).trans (hN (k i) (hk i) i)
  have hv' : vert π a N ≤ C * vert π a h := by simpa only [vert, v, abs_abs] using hv
  refine le_trans (max_absorb (Real.HolderConjugate.conjExponent ha)
    (fun i => (hπ i).le) hm hn0 ?_) hv'
  calc
    vert π a M = ∑ i, c i * rowMap (R (s i)) v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change π i * |M i| ^ a = π i * M i ^ (a - 1) * M i
      rw [abs_of_nonneg (hm i), mul_assoc,
        ← Real.rpow_add_one' (hm i) (show a - 1 + 1 ≠ 0 by linarith), sub_add_cancel]
    _ = _ := he
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (mul_le_mul_of_nonneg_left (hn i) (hc i)).trans_eq
        (by unfold c; ring)

end Lewis.Bridge

