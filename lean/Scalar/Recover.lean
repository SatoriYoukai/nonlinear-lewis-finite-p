import Scalar.RecoverSpectral
import Scalar.RecoverJensen

/-! Recovery of the gradient from finite dyadic estimates. The average is
taken with weight du/(2u), so the normalization is half the one obtained
with du/u. Only the positivity and universality of this constant matter. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Lewis.Bridge

namespace Recovery

variable {V : Type*} [Fintype V] {B D : V → V → ℝ} {π : V → ℝ}

theorem integrated_window (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (f : V → ℝ)
    (n : ℕ) (i : V) :
    integrated (window e d f n) i = ∑ k, (e.repr f k * e k i) * coeff (d k) n := by
  let G (k : V) (u : ℝ) :=
    (e.repr f k * e k i) * (block (scale n * d k) (n+n+1) u / (2*u))
  have hi (k : V) : IntervalIntegrable (G k) volume 1 2 :=
    (block_integrable _ _).const_mul _
  simp only [integrated, window, Finset.sum_div, mul_div_assoc]
  rw [intervalIntegral.integral_finsetSum (f := G) (fun k _ => hi k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold G coeff
  rw [intervalIntegral.integral_const_mul]

theorem diff_limit (hg : Graph B D) (hπ : ∀ i, 0 < π i)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) (f : V → ℝ) (i j : V) :
    Tendsto (fun n => integrated (window e d f n) i - integrated (window e d f n) j)
      atTop (𝓝 (gamma * (f i - f j))) := by
  have hex (x : V) : ∑ k, e.repr f k * e k x = f x := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (e.sum_repr f) x
  let c (k : V) := e.repr f k * e k i - e.repr f k * e k j
  have hl (n : ℕ) :
      integrated (window e d f n) i - integrated (window e d f n) j =
      ∑ k, c k * coeff (d k) n := by
    simp only [integrated_window, c, sub_mul, Finset.sum_sub_distrib]
  have hr : gamma * (f i - f j) = ∑ k, c k * gamma := by
    rw [← Finset.sum_mul]
    simp only [c, Finset.sum_sub_distrib, hex, mul_comm gamma]
  simp only [hl, hr]
  refine tendsto_finsetSum _ fun k _ => ?_
  rcases (hd k).eq_or_lt with hz | hp
  · have hv : ∀ x, lap B π (e k) x = 0 := by
      intro x
      rw [he, ← hz, zero_mul]
    have hc : c k = 0 := by unfold c; rw [zero_mode hg hπ (e k) hv i j, sub_self]
    simp only [hc, zero_mul]
    exact tendsto_const_nhds
  · exact (coeff_limit hp).const_mul _

theorem edge_limit (hg : Graph B D) (hπ : ∀ i, 0 < π i)
    (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ) (hd : ∀ k, 0 ≤ d k)
    (he : ∀ k i, lap B π (e k) i = d k * e k i) (f : V → ℝ)
    (σ : V → V → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => edge D σ r (integrated (window e d f n)))
      atTop (𝓝 (gamma^r * edge D σ r f)) := by
  unfold edge
  simp only [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have hl := (((diff_limit hg hπ e d hd he f i j).div_const (σ i j)).abs.rpow_const
    (Or.inr hr)).const_mul (D i j * σ i j ^ 2)
  rw [mul_div_assoc gamma, abs_mul, abs_of_pos gamma_pos,
    Real.mul_rpow gamma_pos.le (abs_nonneg _), mul_left_comm _ (gamma^r)] at hl
  exact hl

end Recovery

open Recovery

theorem recover {r C : ℝ} (hr : 2 < r) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {V : Type*} [Fintype V] [Nonempty V]
      (B D : V → V → ℝ) (π : V → ℝ), Graph B D → (∀ i, 0 < π i) →
      ∀ (e : Module.Basis V ℝ (V → ℝ)) (d : V → ℝ), (∀ k, 0 ≤ d k) →
      (∀ k i, lap B π (e k) i = d k * e k i) →
      ∀ (R K : ℝ → V → V → ℝ), Flow B π R K →
      (∀ (u : ℝ), 0 < u → ∀ (n : ℕ) (h : V → ℝ),
        edge D (lengths K) r (synthesis K (fun j => u * 2^j) (n+1)
          (fun j i => action (K (u * 2^j)) h i - action (K (u * 2^(j+1))) h i)) ≤
        C * vert π r h) →
      Forward D (lengths K) π (rootMap e d) r C' := by
  have hp := Real.rpow_pos_of_pos gamma_pos r
  refine ⟨C / gamma^r, div_pos hC hp, ?_⟩
  intro V _ _ B D π hg hπ e d hd he R K h hsyn f
  have hr1 : 1 ≤ r := by linarith
  have hu (n : ℕ) :
      edge D (lengths K) r (integrated (window e d f n)) ≤ C * vert π r (rootMap e d f) := by
    refine edge_integrated_le (window_cont e d f n) hg.dnn (lengths K) hr1 ?_
    intro u hup
    rw [window_eq h e d hd he f n hup]
    exact hsyn _ (mul_pos hup (scale_pos n)) (n+n) (rootMap e d f)
  have hlim := le_of_tendsto'
    (edge_limit hg hπ e d hd he f (lengths K) (zero_le_one.trans hr1)) hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ (gamma^r)]
  exact hlim

end Lewis.Bridge
