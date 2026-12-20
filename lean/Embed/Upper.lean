import Embed.Comparison
import Embed.Realize
import Embed.Scale

/-! Pointwise Euclidean embeddings for all finite subsets of real Lp([0,1]). -/

noncomputable section
namespace Lewis.Bridge

/-- Admissible distortions with a noncontracting scaling. -/
def admissible {p : ℝ} (s : Finset (RealLp p)) : Set ℝ :=
  {L | 1 ≤ L ∧ ∃ J : s → HilbertTarget, ∀ x y : s,
    dist (x : RealLp p) (y : RealLp p) ≤ dist (J x) (J y) ∧
    dist (J x) (J y) ≤ L * dist (x : RealLp p) (y : RealLp p)}

/-- One map works for every pair of points of a given set. -/
theorem embedding_upper (p : ℝ) (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ s : Finset (RealLp p),
      2 ≤ s.card → s.card ≤ n → A * Real.log n ^ |1 / 2 - 1 / p| ∈ admissible s := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨C, hC, hc⟩ := comparison_lp p hp
  refine ⟨upperCost p C, upperCost_pos p hC, ?_⟩
  intro n _ s hs hn
  have hN : 2 ≤ Fintype.card s := by rw [Fintype.card_coe]; exact hs
  let _ : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp hN
  have hlog : 0 < Real.log (Fintype.card s) :=
    Real.log_pos (by exact_mod_cast (show 1 < Fintype.card s from hN))
  obtain ⟨hL, hK⟩ := upperCost_bound p hC hN (by rw [Fintype.card_coe]; exact hn : Fintype.card s ≤ n)
  let F : s → RealLp p := fun x => x
  have hi : Function.Injective F := Subtype.val_injective
  refine ⟨hL, realize (fun i j => dist (F i) (F j))
    (mul_pos hC (Real.rpow_pos_of_pos hlog _)) hL hK ?_ ?_ ?_ (hc s F)⟩
  · exact fun i j hij => _root_.dist_pos.mpr (hi.ne hij)
  · exact fun i j => dist_comm _ _
  · exact fun i => dist_self _

end Lewis.Bridge
