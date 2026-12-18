import Nuttall.DeficitIActualNativeSquareSliceUniqueFragments

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section
set_option autoImplicit false

/-- An unmarked height strictly inside the square belongs to an actual
sorted gap of the exact calendar used to build the square. -/
theorem firstMode_square_unmarked_height_in_some_band
    (marks : Finset ℝ) {T y : ℝ} {n : ℕ} (Y : Fin (n+2) → ℝ)
    (bandOf : Fin (n+1) ≃
      (d8ActualTrimmedSquareHeightGaps (insert (-T) (insert T marks)) (-T) T : Set (ℝ×ℝ)))
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (hy : y ∈ Ioo (-T) T) (hReg : y ∉ marks) :
    ∃ i : Fin (n+1), y ∈ Ioo (Y i.castSucc) (Y i.succ) := by
  classical
  let G := insert (-T) (insert T marks)
  have hB : -T ∈ G := Finset.mem_insert_self _ _
  have hT : T ∈ G := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn : y ∉ G := by
    intro hm
    simp only [G,Finset.mem_insert] at hm
    rcases hm with he| he|he
    · exact (ne_of_gt hy.1) he
    · exact (ne_of_lt hy.2) he
    · exact hReg he
  obtain ⟨l,r,hl,hr,hyG,hGap⟩ := physical_finite_events_adjacent_gap G hB hT hy hn
  have hBl : -T ≤ l := by
    by_contra he
    exact Set.disjoint_left.mp hGap ⟨lt_of_not_ge he,hy.1.trans hyG.2⟩ hB
  have hrT : r ≤ T := by
    by_contra he
    exact Set.disjoint_left.mp hGap ⟨hyG.1.trans hy.2,lt_of_not_ge he⟩ hT
  have hg (z : ℝ×ℝ) : z ∈ d8ActualTrimmedSquareHeightGaps G (-T) T ↔
      z.1 ∈ G ∧ z.2 ∈ G ∧ -T ≤ z.1 ∧ z.2 ≤ T ∧ z.1 < z.2 ∧
        Disjoint (Ioo z.1 z.2) (G : Set ℝ) := by
    have hp : z ∈ G.product G ↔ z.1 ∈ G ∧ z.2 ∈ G := Finset.mem_product
    simp only [d8ActualTrimmedSquareHeightGaps,Finset.mem_filter,hp,and_assoc]
  let g : (d8ActualTrimmedSquareHeightGaps G (-T) T : Set (ℝ×ℝ)) :=
    ⟨(l,r),(hg _).mpr ⟨hl,hr,hBl,hrT,hyG.1.trans hyG.2,hGap⟩⟩
  let i := bandOf.symm g
  have he : (l,r) = (Y i.castSucc,Y i.succ) := by
    have H := hBand i
    rw [show bandOf i = g from bandOf.apply_symm_apply g] at H
    exact H
  have hL : l = Y i.castSucc := congrArg Prod.fst he
  have hR : r = Y i.succ := congrArg Prod.snd he
  refine ⟨i,?_⟩
  rw [← hL,← hR]
  exact hyG

end
end Nuttall.DeficitII
