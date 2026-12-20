import Scalar.PathResolvent
import Scalar.PathJensen
import Scalar.MaxDoob
import Scalar.Square

noncomputable section

open scoped BigOperators

namespace Lewis.Bridge

variable {V : Type*} [Fintype V]
variable {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}

/-- The maximal estimate for the squared resolvents on any finite positive grid. -/
theorem kernel_max (h : Flow B π R K) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    {a : ℝ} (ha : 1 < a) (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hm : Monotone t)
    (n : ℕ) (f : V → ℝ) :
    ∃ M : V → ℝ, (∀ j ≤ n, ∀ x, |rowMap (K (t j)) f x| ≤ M x) ∧
      vert π a M ≤ (a / (a - 1))^a * vert π a f := by
  let m := n + 1
  let P := rotaStep R t
  let w := pathWeight m P π
  let Z (k : ℕ) := rotaProcess R t f m (m - k)
  let X (ω : MarkovPath V m) := f (pathState ω 0)
  have hp := rotaStep_nonneg h t ht hm
  have hmass := rotaStep_mass h t ht hm
  have hπ0 (x : V) : 0 ≤ π x := (hπ x).le
  have hw := pathWeight_nonneg m P π hp hπ0
  have htest (k : ℕ) (_hk : k < m) (F : MarkovPath V m → ℝ)
      (hF : ∀ ω ω', (∀ l ≤ k, Z l ω = Z l ω') → F ω = F ω') :
      (∑ ω, w ω * Z k ω * F ω) = ∑ ω, w ω * X ω * F ω := by
    have hfuture (ω ω' : MarkovPath V m)
        (hω : ∀ j, m - k ≤ j → j ≤ m →
          rotaProcess R t f m j ω = rotaProcess R t f m j ω') : F ω = F ω' := by
      refine hF ω ω' fun l hl => ?_
      exact hω (m - l) (by omega) (by omega)
    exact (rota_moment h hs hπ t ht hm m (m - k) (Nat.sub_le m k) f F hfuture).symm
  obtain ⟨M, hM, hbound⟩ := max_doob ha w Z X m hw htest
  have hM0 (ω : MarkovPath V m) : 0 ≤ M ω :=
    (abs_nonneg (Z 0 ω)).trans (hM 0 (Nat.zero_lt_succ n) ω)
  refine ⟨pathAverage m P M, ?_, ?_⟩
  · intro j hj x
    have hjm : j < m := Nat.lt_succ_of_le hj
    rw [← rota_average h t ht hm m j hjm f x]
    refine pathAverage_abs_le m P hp _ M (fun ω => ?_) x
    have hindex : m - (j + 1) < m := by omega
    have hreindex : m - (m - (j + 1)) = j + 1 := by omega
    simpa only [Z, hreindex] using hM (m - (j + 1)) hindex ω
  · calc
      _ ≤ vert w a M := vert_pathAverage_le m P π hp hmass hπ0 M hM0 ha.le
      _ ≤ (a / (a - 1))^a * vert w a X := hbound
      _ = _ := congrArg ((a / (a - 1))^a * ·) (vert_path_initial m P π hmass f a)

/-- The square function estimate for adjacent squared resolvents on a finite positive grid. -/
theorem kernel_square (h : Flow B π R K) (hs : ∀ i j, B i j = B j i) (hπ : ∀ i, 0 < π i)
    {r : ℝ} (hr : 2 < r) (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (hm : Monotone t)
    (n : ℕ) (f : V → ℝ) :
    vert π (r / 2)
      (fun i => ∑ j ∈ Finset.range (n + 1),
        (action (K (t j)) f i - action (K (t (j + 1))) f i)^2) ≤
      squareConst r * vert π r f := by
  let m := n + 2
  let P := rotaStep R t
  let w := pathWeight m P π
  let Z := rotaProcess R t f m
  let D (i : ℕ) (ω : MarkovPath V m) := Z i ω - Z (i + 1) ω
  let J (ω : MarkovPath V m) := ∑ i ∈ Finset.range (n + 1), (D (i + 1) ω)^2
  let S (ω : MarkovPath V m) := ∑ i ∈ Finset.range m, (D i ω)^2
  let A (x : V) := ∑ j ∈ Finset.range (n + 1),
    (action (K (t j)) f x - action (K (t (j + 1))) f x)^2
  have hp := rotaStep_nonneg h t ht hm
  have hmass := rotaStep_mass h t ht hm
  have hπ0 (x : V) : 0 ≤ π x := (hπ x).le
  have hw := pathWeight_nonneg m P π hp hπ0
  have htest (i : ℕ) (hi : i < m) (g : MarkovPath V m → ℝ)
      (hg : ∀ ω ω', (∀ j, i < j → j ≤ m → Z j ω = Z j ω') → g ω = g ω') :
      (∑ ω, w ω * (Z i ω - Z (i + 1) ω) * g ω) = 0 := by
    have hg₁ (ω ω' : MarkovPath V m)
        (he : ∀ j, i ≤ j → j ≤ m → Z j ω = Z j ω') : g ω = g ω' :=
      hg ω ω' fun j hj hjm => he j hj.le hjm
    have h₁ := rota_moment h hs hπ t ht hm m i hi.le f g hg₁
    have h₂ := rota_moment h hs hπ t ht hm m (i + 1) (Nat.succ_le_of_lt hi) f g hg
    have heq := h₁.symm.trans h₂
    change (∑ ω, w ω * Z i ω * g ω) = ∑ ω, w ω * Z (i + 1) ω * g ω at heq
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, heq, sub_self]
  have hproj (j : ℕ) (hj : j ∈ Finset.range (n + 1)) (x : V) :
      pathAverage m P (D (j + 1)) x = action (K (t j)) f x - action (K (t (j + 1))) f x := by
    have hjm : j < m := by have := Finset.mem_range.mp hj; omega
    have hjm' : j + 1 < m := by have := Finset.mem_range.mp hj; omega
    change pathAverage m P (fun ω => rotaProcess R t f m (j + 1) ω -
      rotaProcess R t f m (j + 1 + 1) ω) x = _
    rw [pathAverage_sub, rota_average h t ht hm m j hjm, rota_average h t ht hm m (j + 1) hjm']
    rfl
  have ha : 1 ≤ r / 2 := by linarith
  have hJ (x : V) : A x ^ (r / 2) ≤ pathAverage m P (fun ω => J ω ^ (r / 2)) x := by
    have he : A x = ∑ j ∈ Finset.range (n + 1), (pathAverage m P (D (j + 1)) x)^2 := by
      exact Finset.sum_congr rfl fun j hj => by rw [hproj j hj x]
    rw [he]
    exact pathAverage_square_sum_le m P hp hmass (Finset.range (n + 1)) (fun j => D (j + 1)) ha x
  have hJS (ω : MarkovPath V m) : J ω ≤ S ω := by
    change (∑ i ∈ Finset.range (n + 1), (D (i + 1) ω)^2) ≤
      ∑ i ∈ Finset.range ((n + 1) + 1), (D i ω)^2
    rw [Finset.sum_range_succ' (fun i => (D i ω)^2) (n + 1)]
    exact le_add_of_nonneg_right (sq_nonneg (D 0 ω))
  change vert π (r / 2) A ≤ _
  calc
    _ ≤ ∑ x, π x * pathAverage m P (fun ω => J ω ^ (r / 2)) x := by
      unfold vert
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ0 x)
      have hAx : 0 ≤ A x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_of_nonneg hAx]
      exact hJ x
    _ = ∑ ω, w ω * J ω ^ (r / 2) := sum_pathAverage m P π _
    _ ≤ ∑ ω, w ω * S ω ^ (r / 2) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hJS ω)
        (zero_le_one.trans ha)
    _ ≤ squareConst r * ∑ ω, w ω * |Z 0 ω| ^ r := martingale_square hr m w Z hw htest
    _ = _ := by
      change squareConst r * vert w r (Z 0) = _
      have hZ : Z 0 = fun ω => f (pathState ω 0) := funext (rotaProcess_zero h t f m)
      rw [hZ]
      exact congrArg (squareConst r * ·) (vert_path_initial m P π hmass f r)

end Lewis.Bridge
