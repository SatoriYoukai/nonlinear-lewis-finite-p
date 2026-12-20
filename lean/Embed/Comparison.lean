import Embed.Input

/-! The graph comparison for arbitrary finite families in real Lp([0,1]). -/

noncomputable section
namespace Lewis.Bridge

theorem comparison_lp (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [Nontrivial V] (F : V → RealLp p),
      Compares (fun i j => dist (F i) (F j))
        (C * Real.log (Fintype.card V) ^ |1 - 2 / p|) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨C, hC, hc⟩ := comparison_all p hp
  refine ⟨C, hC, ?_⟩
  intro V _ _ F
  refine moment_extend hp ?_ _ (fun _ _ => dist_nonneg) (input_moment hp F)
  intro W _ G B D hb hs hz hd hds hdz hdom
  exact hc V W B D hb hs hz hd hds hdz hdom G

end Lewis.Bridge
