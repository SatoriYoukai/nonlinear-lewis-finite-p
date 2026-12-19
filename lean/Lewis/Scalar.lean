import Mathlib

noncomputable section

open scoped BigOperators

namespace Lewis

private theorem two_mul_sub_le_mul_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) ≤ (x + 1) * Real.log x := by
  let g : ℝ → ℝ := fun y => Real.log y - 2 * (y - 1) / (y + 1)
  have hg (y : ℝ) (hy : 0 < y) :
      HasDerivAt g (y⁻¹ - (2 * (y + 1) - 2 * (y - 1)) / (y + 1)^2) y := by
    have hnum : HasDerivAt (fun z : ℝ => 2 * (z - 1)) 2 y := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id y).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun z : ℝ => z + 1) 1 y :=
      (hasDerivAt_id y).add_const 1
    have hden_ne : y + 1 ≠ 0 := by positivity
    simpa only [g, mul_one] using
      (Real.hasDerivAt_log hy.ne').fun_sub (hnum.fun_div hden hden_ne)
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · intro y hy
      exact (hg y hy).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro y hy
      exact (hg y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro y hy
      have hy' : 0 < y := hy
      have hy1 : 0 < y + 1 := by positivity
      rw [(hg y hy').deriv]
      have hderiv :
          y⁻¹ - (2 * (y + 1) - 2 * (y - 1)) / (y + 1)^2 =
            (y - 1)^2 / (y * (y + 1)^2) := by
        field_simp [hy'.ne', hy1.ne']
        ring
      rw [hderiv]
      positivity
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : (1 : ℝ) ∈ Set.Ioi 0 := (zero_lt_one : (0 : ℝ) < 1)
  have hval : g 1 ≤ g x := hmono h1 hx0 hx
  have hval' : 0 ≤ Real.log x - 2 * (x - 1) / (x + 1) := by
    simpa [g] using hval
  have hx1 : 0 < x + 1 := by positivity
  simpa only [mul_comm (Real.log x) (x + 1)] using
    (div_le_iff₀ hx1).mp (sub_nonneg.mp hval')

private theorem log_sqrt_gap_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    4 * (Real.sqrt a - Real.sqrt b)^2 ≤ (a - b) * (Real.log a - Real.log b) := by
  have hu := Real.sqrt_pos.2 ha
  have hv := Real.sqrt_pos.2 hb
  have huv := Real.sqrt_le_sqrt hba
  have hr : 1 ≤ Real.sqrt a / Real.sqrt b :=
    (le_div_iff₀ hv).2 (by simpa only [one_mul] using huv)
  have hlog := two_mul_sub_le_mul_log hr
  rw [Real.log_div hu.ne' hv.ne'] at hlog
  have hscaled := mul_le_mul_of_nonneg_right hlog hv.le
  have hleft : 2 * (Real.sqrt a / Real.sqrt b - 1) * Real.sqrt b =
      2 * (Real.sqrt a - Real.sqrt b) := by
    field_simp [hv.ne']
  have hright : (Real.sqrt a / Real.sqrt b + 1) *
      (Real.log (Real.sqrt a) - Real.log (Real.sqrt b)) * Real.sqrt b =
      (Real.sqrt a + Real.sqrt b) * (Real.log (Real.sqrt a) - Real.log (Real.sqrt b)) := by
    field_simp [hv.ne']
  rw [hleft, hright, Real.log_sqrt ha.le, Real.log_sqrt hb.le] at hscaled
  have hprod := mul_le_mul_of_nonneg_left hscaled (sub_nonneg.mpr huv)
  have hfactor : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    calc
      a - b = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by
        rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      _ = _ := by ring
  rw [hfactor]
  nlinarith only [hprod]

theorem log_sqrt_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * (Real.sqrt a - Real.sqrt b)^2 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total b a with hba | hab
  · exact log_sqrt_gap_of_le ha hb hba
  · calc
      4 * (Real.sqrt a - Real.sqrt b)^2 = 4 * (Real.sqrt b - Real.sqrt a)^2 := by ring
      _ ≤ (b - a) * (Real.log b - Real.log a) := log_sqrt_gap_of_le hb ha hab
      _ = (a - b) * (Real.log a - Real.log b) := by ring

theorem row_entropy_bounds {V : Type*} [Fintype V] [Nonempty V] (q : V → ℝ)
    (hp : ∀ z, 0 < q z) (hs : ∑ z, q z = 1) :
    0 ≤ ∑ z, -(q z * Real.log (q z)) ∧
      ∑ z, -(q z * Real.log (q z)) ≤ Real.log (Fintype.card V) := by
  classical
  constructor
  · refine Finset.sum_nonneg fun z _ => ?_
    have hq1 : q z ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun w _ => (hp w).le) (Finset.mem_univ z)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp z).le
      (Real.log_nonpos (hp z).le hq1))
  · let n : ℝ := Fintype.card V
    have hn : 0 < n := by
      change 0 < (Fintype.card V : ℝ)
      exact_mod_cast (Fintype.card_pos (α := V))
    have hpoint (z : V) : -(q z * Real.log (q z)) ≤
        q z * Real.log n + (n⁻¹ - q z) := by
      have h := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hn (hp z)))
      have hm := mul_le_mul_of_nonneg_left h (hp z).le
      rw [Real.log_div one_ne_zero (mul_ne_zero hn.ne' (hp z).ne'), Real.log_one,
        Real.log_mul hn.ne' (hp z).ne'] at hm
      have hcancel : q z * (1 / (n * q z) - 1) = n⁻¹ - q z := by
        field_simp [hn.ne', (hp z).ne']
      rw [hcancel] at hm
      nlinarith only [hm]
    have hconst : (∑ _ : V, n⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    calc
      (∑ z, -(q z * Real.log (q z))) ≤ ∑ z, (q z * Real.log n + (n⁻¹ - q z)) :=
        Finset.sum_le_sum (fun z _ => hpoint z)
      _ = Real.log n := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hconst, hs,
          one_mul, sub_self, add_zero]

theorem log_flux_le {f q u t : ℝ} (hf : 0 < f) (hq : 0 < q) (ht : 0 ≤ t)
    (he : q - f = t * u) : u * Real.log f ≤ u * Real.log q := by
  rcases le_total 0 u with hu | hu
  · have h : 0 ≤ q - f := by rw [he]; exact mul_nonneg ht hu
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hf (sub_nonneg.mp h)) hu
  · have h : q - f ≤ 0 := by rw [he]; exact mul_nonpos_of_nonneg_of_nonpos ht hu
    exact mul_le_mul_of_nonpos_left (Real.log_le_log hq (sub_nonpos.mp h)) hu

end Lewis
