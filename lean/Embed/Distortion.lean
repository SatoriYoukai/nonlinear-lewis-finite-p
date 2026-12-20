import Embed.Upper

/-! Euclidean distortion with the infimum over scalings and maps,
and its supremum over sets with between two and n points. -/

open MeasureTheory
noncomputable section
namespace Lewis.Bridge

def c₂ {p : ℝ} (s : Finset (RealLp p)) : ℝ := sInf (admissible s)

def distortionSet (p : ℝ) (n : ℕ) : Set ℝ :=
  {D | ∃ s : Finset (RealLp p), 2 ≤ s.card ∧ s.card ≤ n ∧ D = c₂ s}

def c₂n (p : ℝ) (n : ℕ) : ℝ := sSup (distortionSet p n)

/-- The infimum for each eligible set is over a nonempty set bounded below by one. -/
theorem admissible_nonempty {p : ℝ} (hp : 1 < p) (s : Finset (RealLp p))
    (hs : 2 ≤ s.card) : (admissible s).Nonempty ∧ BddBelow (admissible s) := by
  obtain ⟨A, _, h⟩ := embedding_upper p hp
  exact ⟨⟨_, h s.card hs s hs le_rfl⟩, ⟨1, fun _ hL => hL.1⟩⟩

theorem distortionSet_nonempty {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) :
    (distortionSet p n).Nonempty := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let v : RealLp p := Lp.const (ENNReal.ofReal p) unitMass (1:ℝ)
  have h0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have he : ‖v‖ = 1 := by
    unfold v
    rw [Lp.norm_const' _ _ _ h0 ENNReal.ofReal_ne_top]
    simp
  have hv : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  let s : Finset (RealLp p) := {v, 0}
  have hs : s.card = 2 := Finset.card_pair hv
  exact ⟨c₂ s, s, hs.ge, hs.le.trans hn, rfl⟩

/-- Upper bound for the exact real Lp model for every fixed p above one. -/
theorem distortion_upper (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      c₂n p n ≤ A * Real.log n ^ |1 / 2 - 1 / p| := by
  obtain ⟨A, hA, h⟩ := embedding_upper p hp
  refine ⟨A, hA, ?_⟩
  intro n hn
  apply csSup_le (distortionSet_nonempty hp hn)
  rintro _ ⟨s, hs, hsn, rfl⟩
  exact csInf_le (admissible_nonempty hp s hs).2 (h n hn s hs hsn)

end Lewis.Bridge
