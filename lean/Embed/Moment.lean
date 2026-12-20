import Embed.Defs

/-! Finite-coordinate p-th distance moments and continuity of graph comparison. -/

namespace Lewis.Bridge

/-- A single real coordinate realizes its scalar difference matrix. -/
theorem moment_single (V : Type) (p : ℝ) (f : V → ℝ) :
    (fun e : V × V => |f e.1 - f e.2| ^ p) ∈ momentsCone V p := by
  refine ⟨Unit, inferInstance, fun _ => f, ?_⟩
  intro i j
  simp

theorem moment_zero (V : Type) {p : ℝ} (hp : 1 < p) : 0 ∈ momentsCone V p := by
  change (fun _ : V × V => (0 : ℝ)) ∈ momentsCone V p
  have h := moment_single V p (fun _ => 0)
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [sub_self, abs_zero, Real.zero_rpow hp0.ne'] using h

/-- Concatenate two finite coordinate families using their disjoint sum. -/
theorem moment_add {V : Type} {p : ℝ} {x y : V × V → ℝ}
    (hx : x ∈ momentsCone V p) (hy : y ∈ momentsCone V p) :
    x + y ∈ momentsCone V p := by
  obtain ⟨W, hW, F, hF⟩ := hx
  obtain ⟨U, hU, G, hG⟩ := hy
  let _ : Fintype W := hW
  let _ : Fintype U := hU
  refine ⟨W ⊕ U, inferInstance, Sum.elim F G, ?_⟩
  intro i j
  simp only [Pi.add_apply, hF i j, hG i j, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Multiplying each coordinate by the p-th root scales the moment by c. -/
theorem moment_smul (V : Type) {p : ℝ} (hp : 1 < p) :
    ∀ c : ℝ, 0 ≤ c → ∀ x ∈ momentsCone V p, c • x ∈ momentsCone V p := by
  intro c hc x hx
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨W, hW, F, hF⟩ := hx
  refine ⟨W, hW, fun k i => c ^ (1 / p) * F k i, ?_⟩
  intro i j
  rw [Pi.smul_apply, smul_eq_mul, hF i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg hc _) (abs_nonneg _), one_div,
    Real.rpow_inv_rpow hc hp0.ne']

theorem moment_convex (V : Type) {p : ℝ} (hp : 1 < p) :
    Convex ℝ (momentsCone V p) := by
  intro x hx y hy a b ha hb _
  exact moment_add (moment_smul V hp a ha x hx) (moment_smul V hp b hb y hy)

/-- A graph inequality uniform in the coordinate dimension passes to limits
of the p-th distance moment matrices. The root is continuous even at zero. -/
theorem moment_extend {p C : ℝ} (hp : 1 < p) {V : Type} [Fintype V]
    (h : ∀ W : Type, ∀ [Fintype W] (F : W → V → ℝ), Compares (distP p F) C)
    (d : V → V → ℝ) (hd : ∀ i j, 0 ≤ d i j)
    (hc : (fun e : V × V => d e.1 e.2 ^ p) ∈ closure (momentsCone V p)) :
    Compares d C := by
  intro B D hb hs hb0 hd' hds hd0 hdom
  have hp0 : 0 < p := zero_lt_one.trans hp
  let δ : (V × V → ℝ) → V → V → ℝ := fun x i j => x (i, j) ^ (1 / p)
  have hδ (i j : V) : Continuous (fun x => δ x i j) :=
    (continuous_apply (i, j)).rpow_const (fun _ => Or.inr (div_nonneg zero_le_one hp0.le))
  have hm (E : V → V → ℝ) : Continuous (fun x => mass E (δ x)) := by
    unfold mass
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((hδ i j).pow 2)
  have hcone : ∀ x ∈ momentsCone V p, mass D (δ x) ≤ C * mass B (δ x) := by
    intro x hx
    obtain ⟨W, hW, F, hF⟩ := hx
    let _ : Fintype W := hW
    have he : δ x = distP p F := by
      funext i j
      simp only [δ, distP, hF i j]
    rw [he]
    exact h W F B D hb hs hb0 hd' hds hd0 hdom
  have hlim := le_on_closure (f := fun x => mass D (δ x)) (g := fun x => C * mass B (δ x))
    hcone (hm D).continuousOn (continuous_const.mul (hm B)).continuousOn hc
  have he : δ (fun e : V × V => d e.1 e.2 ^ p) = d := by
    funext i j
    change (d i j ^ p) ^ (1 / p) = d i j
    rw [one_div, Real.rpow_rpow_inv (hd i j) hp0.ne']
  rwa [he] at hlim

end Lewis.Bridge
