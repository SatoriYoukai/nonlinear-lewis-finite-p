import Lower.Corner
import Lower.DiamondStep

/-! A finite witness by induction on the number of remaining levels.
Siblings can reuse the remaining coordinates. Coincidences in their union
only decrease the cardinality, and every side still has its own certificate. -/

namespace Lewis.Bridge

theorem diamond_aux {W : Type} [Fintype W] {p δ : ℝ} (hp : 2 < p) (hδ : 0 < δ)
    (k : ℕ) (a b : W → ℝ) (S : Finset W) (hS : k ≤ S.card) (he : ∀ i ∈ S, a i = b i) :
    ∃ s : Finset (W → ℝ), a ∈ s ∧ b ∈ s ∧ s.card ≤ 2 * 4 ^ k ∧
      ∀ (J : (W → ℝ) → HilbertTarget) (L : ℝ), 1 ≤ L →
        (∀ x ∈ s, ∀ y ∈ s, vec p x y ≤ dist (J x) (J y) ∧
          dist (J x) (J y) ≤ L * vec p x y) →
        dist (J a) (J b)^2 + (k : ℝ) * δ^2 * (vec p a b)^2 ≤
          ((1 + δ^p)^(2/p))^k * L^2 * (vec p a b)^2 := by
  classical
  induction k generalizing a b S with
  | zero =>
    refine ⟨{a, b}, by simp, by simp, ?_, ?_⟩
    · exact Finset.card_le_two
    · intro J L _ hJ
      have hd := (hJ a (by simp) b (by simp)).2
      simpa only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul, mul_pow] using
        pow_le_pow_left₀ dist_nonneg hd 2
  | succ k ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨c, d, hac, had, hbc, hbd, hcd, hrest⟩ := corner hp hδ a b i (he i hi)
    have hk : k ≤ (S.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    have hs (j : W) (hj : j ∈ S.erase i) : a j = b j ∧ a j = c j ∧ a j = d j := by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
      exact ⟨he j hm, hrest j hne (he j hm)⟩
    obtain ⟨A, ha, hc, hA, fa⟩ := ih a c (S.erase i) hk (fun j hj => (hs j hj).2.1)
    obtain ⟨B, _, hd, hB, fb⟩ := ih a d (S.erase i) hk (fun j hj => (hs j hj).2.2)
    obtain ⟨C, hb, _, hC, fc⟩ := ih b c (S.erase i) hk
      (fun j hj => (hs j hj).1.symm.trans (hs j hj).2.1)
    obtain ⟨D, _, _, hD, fd⟩ := ih b d (S.erase i) hk
      (fun j hj => (hs j hj).1.symm.trans (hs j hj).2.2)
    let s := (A ∪ B) ∪ (C ∪ D)
    have sa : A ⊆ s := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have sb : B ⊆ s := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have sc : C ⊆ s := fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    have sd : D ⊆ s := fun _ hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
    refine ⟨s, sa ha, sc hb, diamond_union k A B C D hA hB hC hD, ?_⟩
    intro J L hL hJ
    have ja := fa J L hL (fun x hx y hy => hJ x (sa hx) y (sa hy))
    have jb := fb J L hL (fun x hx y hy => hJ x (sb hx) y (sb hy))
    have jc := fc J L hL (fun x hx y hy => hJ x (sc hx) y (sc hy))
    have jd := fd J L hL (fun x hx y hy => hJ x (sd hx) y (sd hy))
    rw [hac] at ja
    rw [had] at jb
    rw [hbc] at jc
    rw [hbd] at jd
    have hy := pow_le_pow_left₀ (vec_nn p c d) (hJ c (sa hc) d (sb hd)).1 2
    rw [hcd, ← mul_pow] at hy
    have hquad := quad (J a) (J b) (J c) (J d)
    rw [dist_comm (J c) (J b), dist_comm (J d) (J a)] at hquad
    have hr : 1 ≤ (1 + δ ^ p) ^ (2 / p) :=
      Real.one_le_rpow (le_add_of_nonneg_right (Real.rpow_nonneg hδ.le p))
        (div_nonneg (by norm_num) (by linarith only [hp]))
    exact diamond_numeric k _ L δ _ _ _ _ _ _ _ hr hquad hy ja jc jd jb

end Lewis.Bridge
