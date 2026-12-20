import Bridge.Geometry

/-!
Quadratic synthesis for diagonal multipliers on a weighted finite set.
An arbitrary eigenbasis need not be orthogonal inside repeated eigenspaces.
Self-adjointness of each multiplier follows from constancy on those spaces.
-/

noncomputable section
namespace Lewis.Bridge.Frame

variable {V : Type*} [Fintype V] {π : V → ℝ} {B : V → V → ℝ}
  {e : Module.Basis V ℝ (V → ℝ)} {d : V → ℝ}

private def pairing (π a : V → ℝ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun := obsPair π a
  map_add' := by
    intro f g
    simp only [obsPair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [obsPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem flip (x y : V → ℝ) : obsPair π x y = obsPair π y x := by
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem pair_smul (x y : V → ℝ) (c : ℝ) :
    obsPair π x (c • y) = c * obsPair π x y :=
  map_smul (pairing π x) c y

private theorem pair_sum {ι : Type*} (s : Finset ι) (x : V → ℝ) (y : ι → V → ℝ) :
    obsPair π x (∑ i ∈ s, y i) = ∑ i ∈ s, obsPair π x (y i) :=
  map_sum (pairing π x) y s

private theorem expand (M : (V → ℝ) →ₗ[ℝ] (V → ℝ)) (x y : V → ℝ)
    (e : Module.Basis V ℝ (V → ℝ)) :
    obsPair π x (M y) =
      ∑ i, ∑ j, (e.repr x) i * ((e.repr y) j * obsPair π (e i) (M (e j))) := by
  calc
    _ = obsPair π (M y) (∑ i, (e.repr x) i • e i) := by rw [e.sum_repr, flip]
    _ = _ := by
      rw [pair_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pair_smul, flip, ← Finset.mul_sum]
      congr 1
      have h := congrArg (fun z => obsPair π (e i) (M z)) (e.sum_repr y)
      simpa only [map_sum, map_smul, pair_sum, pair_smul] using h.symm

theorem symmetric (h : ObstacleOperator B π (rootMap e d)) (hd : ∀ i, 0 ≤ d i)
    {M : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {m : ℝ → ℝ}
    (hm : ∀ i, M (e i) = m (d i) • e i) (x y : V → ℝ) :
    obsPair π x (M y) = obsPair π y (M x) := by
  rw [expand M x y e, expand M y x e, Finset.sum_comm (f := fun i j =>
    (e.repr y) i * ((e.repr x) j * obsPair π (e i) (M (e j))))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hm i, hm j, pair_smul, pair_smul, flip (e j) (e i)]
  have he := h.symm (e i) (e j)
  rw [rootMap_apply, rootMap_apply, pair_smul, pair_smul, flip (e j) (e i)] at he
  rcases (mul_eq_mul_right_iff.mp he) with heq | heq
  · have hz : d j = d i := by
      rw [← Real.sq_sqrt (hd j), heq, Real.sq_sqrt (hd i)]
    rw [hz]
    ring
  · rw [heq]; ring

omit [Fintype V] in
private theorem total (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ)
    (n : ℕ) (M : ℕ → (V → ℝ) →ₗ[ℝ] (V → ℝ)) (m : ℕ → ℝ → ℝ)
    (hm : ∀ j i, M j (e i) = m j (d i) • e i)
    (hp : ∀ i, (∑ j ∈ Finset.range n, (m j (d i))^2) ≤ 2)
    (x : V → ℝ) :
    let T := rootMap e (fun i => 2 - ∑ j ∈ Finset.range n, (m j (d i))^2)
    T (T x) + ∑ j ∈ Finset.range n, M j (M j x) = (2 : ℝ) • x := by
  intro T
  have h : T.comp T + (∑ j ∈ Finset.range n, (M j).comp (M j)) =
      (2 : ℝ) • (LinearMap.id : (V → ℝ) →ₗ[ℝ] (V → ℝ)) := by
    apply e.ext
    intro i
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.id_apply, rootMap_apply, hm, map_smul, smul_smul,
      Real.mul_self_sqrt (sub_nonneg.mpr (hp i)), ← sq, ← Finset.sum_smul]
    rw [← add_smul, sub_add_cancel]
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using LinearMap.congr_fun h x

theorem analysis (hπ : ∀ i, 0 < π i)
    (h : ObstacleOperator B π (rootMap e d)) (hd : ∀ i, 0 ≤ d i)
    (n : ℕ) (M : ℕ → (V → ℝ) →ₗ[ℝ] (V → ℝ)) (m : ℕ → ℝ → ℝ)
    (hm : ∀ j i, M j (e i) = m j (d i) • e i)
    (hp : ∀ i, (∑ j ∈ Finset.range n, (m j (d i))^2) ≤ 2)
    (x : V → ℝ) :
    (∑ j ∈ Finset.range n, obsPair π (M j x) (M j x)) ≤ 2 * obsPair π x x := by
  let T := rootMap e (fun i => 2 - ∑ j ∈ Finset.range n, (m j (d i))^2)
  have hs : obsPair π x (T (T x)) = obsPair π (T x) (T x) :=
    symmetric h hd (M := T) (m := fun s => Real.sqrt (2 - ∑ j ∈ Finset.range n, (m j s)^2))
      (fun i => rootMap_apply _ _ _) x (T x)
  have hn : 0 ≤ obsPair π (T x) (T x) :=
    Finset.sum_nonneg fun i _ => by rw [mul_assoc]; exact mul_nonneg (hπ i).le (mul_self_nonneg _)
  have ht : T (T x) + (∑ j ∈ Finset.range n, M j (M j x)) = (2 : ℝ) • x :=
    total e d n M m hm hp x
  have he : obsPair π x (T (T x)) + obsPair π x (∑ j ∈ Finset.range n, M j (M j x)) =
      2 * obsPair π x x := by
    change pairing π x _ + pairing π x _ = _
    rw [← map_add, ht, map_smul]
    rfl
  rw [pair_sum, hs] at he
  have hm' (j : ℕ) : obsPair π x (M j (M j x)) = obsPair π (M j x) (M j x) :=
    symmetric h hd (hm j) x (M j x)
  simp only [hm'] at he
  linarith only [hn, he]

private theorem young (hπ : ∀ i, 0 < π i) (u v : V → ℝ) :
    4 * obsPair π u v ≤ obsPair π v v + 4 * obsPair π u u := by
  unfold obsPair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_nonneg (hπ i).le (sq_nonneg (v i - 2 * u i))]

theorem bound (hπ : ∀ i, 0 < π i)
    (h : ObstacleOperator B π (rootMap e d)) (hd : ∀ i, 0 ≤ d i)
    (n : ℕ) (M : ℕ → (V → ℝ) →ₗ[ℝ] (V → ℝ)) (m : ℕ → ℝ → ℝ)
    (hm : ∀ j i, M j (e i) = m j (d i) • e i)
    (hp : ∀ i, (∑ j ∈ Finset.range n, (m j (d i))^2) ≤ 2)
    (g : ℕ → V → ℝ) :
    let x := ∑ j ∈ Finset.range n, M j (g j)
    obsPair π x x ≤ 2 * ∑ j ∈ Finset.range n, obsPair π (g j) (g j) := by
  intro x
  have ha := analysis hπ h hd n M m hm hp x
  have hz := calc
    4 * obsPair π x x = 4 * ∑ j ∈ Finset.range n, obsPair π x (M j (g j)) := by
      rw [← pair_sum]
    _ ≤ (∑ j ∈ Finset.range n, obsPair π (M j x) (M j x)) +
      4 * ∑ j ∈ Finset.range n, obsPair π (g j) (g j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [symmetric h hd (hm j) x (g j)]
      exact young hπ _ _
  linarith only [ha, hz]

end Lewis.Bridge.Frame
