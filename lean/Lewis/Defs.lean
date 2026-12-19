import Mathlib

/-! Finite weighted graph conventions. Edge energies use **all ordered pairs**.
Thus the total Dirichlet energy here is twice the unordered-pair expression. -/

noncomputable section

namespace Lewis

variable {V : Type*} [Fintype V]

def lap (B : V → V → ℝ) (π : V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  (π i)⁻¹ * ∑ j, B i j * (f i - f j)

def energy (B : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * (f i - f j)^2

def Dominates (B D : V → V → ℝ) : Prop :=
  ∀ f, energy D f ≤ energy B f

def gap (K : ℝ → V → V → ℝ) (t : ℝ) (i j : V) : ℝ :=
  ∑ z, (Real.sqrt (K t i z) - Real.sqrt (K t j z))^2

def dissipation (D : V → V → ℝ) (K : ℝ → V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ z, energy D (fun i => Real.sqrt (K t i z))

structure Flow (B : V → V → ℝ) (π : V → ℝ) (R K : ℝ → V → V → ℝ) : Prop where
  inverse : ∀ t, 0 ≤ t → ∀ (i z : V), R t i z + t * lap B π (fun j => R t j z) i =
    (by classical exact if i = z then (1 : ℝ) else 0)
  square : ∀ t, 0 ≤ t → ∀ i z, K t i z = ∑ j, R t i j * R t j z
  posR : ∀ t, 0 < t → ∀ i z, 0 < R t i z
  posK : ∀ t, 0 < t → ∀ i z, 0 < K t i z
  massR : ∀ t, 0 ≤ t → ∀ i, ∑ z, R t i z = 1
  massK : ∀ t, 0 ≤ t → ∀ i, ∑ z, K t i z = 1
  contR : ∀ t, 0 ≤ t → ∀ i z, ContinuousAt (fun s => R s i z) t
  contK : ∀ t, 0 ≤ t → ∀ i z, ContinuousAt (fun s => K s i z) t
  diffR : ∀ t, 0 < t → ∀ i z, HasDerivAt (fun s => R s i z)
    (-lap B π (fun j => K t j z) i) t
  flux : ∀ t, 0 < t → ∀ i z, R t i z - K t i z = t * lap B π (fun j => K t j z) i

theorem cont_dissipation {B : V → V → ℝ} {π : V → ℝ} {R K : ℝ → V → V → ℝ}
    (h : Flow B π R K) (D : V → V → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (dissipation D K) t := by
  unfold dissipation energy
  refine tendsto_finsetSum _ fun z _ => tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => ?_
  exact continuousAt_const.mul (((h.contK t ht i z).sqrt.sub
    (h.contK t ht j z).sqrt).pow 2)

end Lewis
