import Scalar.SynthIntegral
import Scalar.SynthWeak

/-! Strong synthesis estimate from the Hilbert estimate and envelope moment bound. -/

open MeasureTheory

namespace Lewis.Bridge

private theorem synth_rescale (r z : ℝ) :
    (32 : ℝ) ^ (r / 2) * (z^2 / 32) ^ (r / 2) = |z| ^ r := by
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity : 0 ≤ z^2 / (32 : ℝ)),
    mul_div_cancel₀ _ (by norm_num : (32 : ℝ) ≠ 0), ← sq_abs z,
    ← Real.rpow_natCast_mul (abs_nonneg z),
    show ((2 : ℕ) : ℝ) * (r / 2) = r by push_cast; ring]

/-- Equation (10) with an explicit uniform constant. With c = α² the normalized
squared output divided by 32 has the distribution bound in synth_weak.
The identity term of the envelope lets us use its moment directly. -/
theorem synth_est {r C : ℝ} (hr : 2 < r) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {V : Type*} [Fintype V] [Nonempty V]
    (B D : V → V → ℝ) (π : V → ℝ) (R K : ℝ → V → V → ℝ),
    Graph B D → (∀ i, 0 < π i) → Flow B π R K →
    (∀ i j, i ≠ j → IntegrableOn (fun s => gap K s i j) (Set.Ioi 0) ∧
      0 < weight K i j) →
    ∀ (t : ℕ → ℝ), (∀ j, 0 < t j) → (∀ j, t (j+1) = 2 * t j) →
    ∀ n : ℕ, (∀ g, energy D (synthesis K t (n+1) g) ≤
      4 * (∑ i, π i * (∑ j ∈ Finset.range (n+1), (g j i)^2))) →
    ∀ g : ℕ → V → ℝ,
    vert π (r/2) (stoppingBudget n (fun j => envelope R K (t j)) (fun j i => (g j i)^2)) ≤
      C * vert π (r/2) (fun i => ∑ j ∈ Finset.range (n+1), (g j i)^2) →
    edge D (lengths K) r (synthesis K t (n+1) g) ≤
      C' * vert π (r/2) (fun i => ∑ j ∈ Finset.range (n+1), (g j i)^2) := by
  have hq : 1 < r / 2 := by linarith
  have hq0 : 0 < r / 2 := zero_lt_one.trans hq
  have hq1 : 0 < r / 2 - 1 := sub_pos.mpr hq
  refine ⟨(32 : ℝ) ^ (r / 2) * ((r / 2 / (r / 2 - 1) * 4) * C), by positivity, ?_⟩
  intro V _ _ B D π R K hG hπ h hi t ht hstep n hL g hθ
  let θ := stoppingBudget n (fun j => envelope R K (t j)) (fun j i => (g j i)^2)
  let f := synthesis K t (n+1) g
  let ν : V × V → ℝ := fun e => D e.1 e.2 * (lengths K e.1 e.2)^2
  let z : V × V → ℝ := fun e => ((f e.1 - f e.2) / lengths K e.1 e.2)^2 / 32
  have hz (e : V × V) : 0 ≤ z e := div_nonneg (sq_nonneg _) (by norm_num)
  have hθ0 (i : V) : 0 ≤ θ i :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (synth_budget_ge h ht n g i)
  have hweak := synth_weak hG hπ h hi ht (fun j => (hstep j).ge) n hL g
  have hm := synth_integrate ν z π θ (L := 4) hq hz hθ0 hweak
  have habs (i : V) : |θ i| = θ i := abs_of_nonneg (hθ0 i)
  have hbound : (∑ i, π i * θ i ^ (r / 2)) ≤
      C * vert π (r/2) (fun i => ∑ j ∈ Finset.range (n+1), (g j i)^2) := by
    change vert π (r / 2) θ ≤ _ at hθ
    simpa only [vert, habs] using hθ
  have he : edge D (lengths K) r f =
      (32 : ℝ) ^ (r / 2) * (∑ e, ν e * z e ^ (r / 2)) := by
    unfold edge
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [ν, z]
    rw [mul_left_comm ((32 : ℝ) ^ (r / 2)), synth_rescale]
  change edge D (lengths K) r f ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hbound (by positivity))) (by positivity)).trans_eq ?_
  ring

end Lewis.Bridge
