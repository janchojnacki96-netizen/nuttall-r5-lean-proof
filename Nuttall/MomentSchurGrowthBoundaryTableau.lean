import Nuttall.MomentSchurGrowthBoundaryEquiv
import Nuttall.MomentSchurGrowthReadTableau

namespace Nuttall

open scoped BigOperators

/-- View one reverse boundary in forward (insertion) order; after
the last insertion the final shape is left unchanged. -/
def schurGrowthIncreasingOfReverse (r : ℕ → ℕ → ℕ) (m : ℕ)
    (hstrip : ∀ j, schurGrowthInterlaces (r (j+1)) (r j))
    (hempty : r m=fun _ => 0) : SchurGrowthChain m where
  rows := fun j => r (m-j)
  start := by simpa only [Nat.sub_zero] using hempty
  strips := by
    intro j
    by_cases hj : j<m
    · change schurGrowthInterlaces (r (m-j)) (r (m-(j+1)))
      rw [show m-j=m-(j+1)+1 by omega]
      exact hstrip _
    · change schurGrowthInterlaces (r (m-j)) (r (m-(j+1)))
      rw [show m-j=0 by omega,show m-(j+1)=0 by omega]
      intro k
      exact ⟨((hstrip 0 k).1.trans (hstrip 0 k).2),le_rfl⟩
  antitoneRow := by
    intro j
    apply antitone_nat_of_succ_le
    intro k
    exact (hstrip (m-j) k).1.trans (hstrip (m-j) k).2

def SchurPairedBoundaries.rowChain {n m : ℕ} (B : SchurPairedBoundaries n m) :
    SchurGrowthChain n :=
  schurGrowthIncreasingOfReverse B.right n B.rightStrip B.rightEmpty

def SchurPairedBoundaries.colChain {n m : ℕ} (B : SchurPairedBoundaries n m) :
    SchurGrowthChain m :=
  schurGrowthIncreasingOfReverse B.bottom m B.bottomStrip B.bottomEmpty

theorem SchurPairedBoundaries.chain_ends {n m : ℕ} (B : SchurPairedBoundaries n m) :
    B.colChain.rows m = B.rowChain.rows n := by
  simpa only [SchurPairedBoundaries.rowChain,SchurPairedBoundaries.colChain,
    schurGrowthIncreasingOfReverse,Nat.sub_self] using B.meet

theorem SchurPairedBoundaries.rowChain_support {n m : ℕ} (B : SchurPairedBoundaries n m)
    {k : ℕ} (hk : n≤k) (t : ℕ) :
    B.rowChain.rows t k=0 := by
  have E := schurGrowthBoundaries_readEntries B
  rw [← E]
  change schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) (n-(n-t)) m k=0
  exact schurGrowthGrid_support_v _ _ _ _ ((Nat.sub_le ..).trans hk)

theorem SchurPairedBoundaries.colChain_support {n m : ℕ} (B : SchurPairedBoundaries n m)
    {k : ℕ} (hk : m≤k) (t : ℕ) :
    B.colChain.rows t k=0 := by
  have E := schurGrowthBoundaries_readEntries B
  rw [← E]
  change schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) n (m-(m-t)) k=0
  exact schurGrowthGrid_support_h _ _ _ _ ((Nat.sub_le ..).trans hk)

/-- Reading the arrival tableau recovers the original reverse
boundary at every time, provided there are enough retained rows. -/
theorem schurGrowthReverseTableau_roundtrip {m L : ℕ} (r : ℕ → ℕ → ℕ)
    (hstrip : ∀ j, schurGrowthInterlaces (r (j+1)) (r j))
    (hempty : r m=fun _ => 0) (hsupport : ∀ t k, L≤k → r t k=0)
    (j : ℕ) :
    let H := schurGrowthIncreasingOfReverse r m hstrip hempty
    schurTableauPrefixRows (H.tableau (n:=L)) (m-j) = r j := by
  dsimp only
  let H := schurGrowthIncreasingOfReverse r m hstrip hempty
  funext i
  have htime : m-j≤m := Nat.sub_le ..
  by_cases hi : i<L
  · rw [schurTableauPrefixRows,dif_pos hi,schurGrowthTableau_prefix_card H ⟨i,hi⟩ htime]
    change r (m-(m-j)) i = r j i
    by_cases hj : j≤m
    · rw [show m-(m-j)=j by omega]
    · have Ant : Antitone (fun t => r t i) :=
        antitone_nat_of_succ_le (fun t => (hstrip t i).2)
      have Hz := Ant (show m≤j by omega)
      change r j i ≤ r m i at Hz
      rw [hempty] at Hz
      rw [show m-(m-j)=m by omega,hempty,Nat.eq_zero_of_le_zero Hz]
  · rw [schurTableauPrefixRows,dif_neg hi,hsupport j i (by omega)]

#print axioms SchurPairedBoundaries.chain_ends
#print axioms schurGrowthReverseTableau_roundtrip

end Nuttall
