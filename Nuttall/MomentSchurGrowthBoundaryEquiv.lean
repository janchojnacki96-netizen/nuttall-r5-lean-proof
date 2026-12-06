import Nuttall.MomentSchurGrowthBijection

namespace Nuttall

/-- Two decreasing boundary chains in reverse coordinates, sharing
their outer partition and ending at empty shapes. -/
@[ext] structure SchurPairedBoundaries (n m : ℕ) where
  bottom : ℕ → ℕ → ℕ
  right : ℕ → ℕ → ℕ
  meet : bottom 0 = right 0
  bottomStrip : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j)
  rightStrip : ∀ i, schurGrowthInterlaces (right (i+1)) (right i)
  bottomEmpty : bottom m = fun _ => 0
  rightEmpty : right n = fun _ => 0

def schurGrowthPad {n m : ℕ} (w : Fin n → Fin m → ℕ) (i j : ℕ) : ℕ :=
  if hi : i<n then if hj : j<m then w ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

private theorem schurGrowthBottom_strip (w : ℕ → ℕ → ℕ) (n m j : ℕ) :
    schurGrowthInterlaces (schurGrowthBottom w n m (j+1)) (schurGrowthBottom w n m j) := by
  by_cases hj : j<m
  · have H : m-j=m-(j+1)+1 := by omega
    unfold schurGrowthBottom
    rw [H]
    exact schurGrowthGrid_h_edge w n (m-(j+1))
  · unfold schurGrowthBottom
    rw [show m-(j+1)=0 by omega,show m-j=0 by omega]
    cases n <;> simp [schurGrowthGrid,schurGrowthInterlaces]

private theorem schurGrowthRight_strip (w : ℕ → ℕ → ℕ) (n m i : ℕ) :
    schurGrowthInterlaces (schurGrowthRight w n m (i+1)) (schurGrowthRight w n m i) := by
  by_cases hi : i<n
  · have H : n-i=n-(i+1)+1 := by omega
    unfold schurGrowthRight
    rw [H]
    exact schurGrowthGrid_v_edge w (n-(i+1)) m
  · unfold schurGrowthRight
    rw [show n-(i+1)=0 by omega,show n-i=0 by omega]
    simp [schurGrowthGrid,schurGrowthInterlaces]

/-- Every natural-entry finite matrix gives a pair of boundary
chains. No determinant identity is assumed in this construction. -/
def schurGrowthBoundaries {n m : ℕ} (w : Fin n → Fin m → ℕ) : SchurPairedBoundaries n m :=
  { bottom := schurGrowthBottom (schurGrowthPad w) n m
    right := schurGrowthRight (schurGrowthPad w) n m
    meet := by simp [schurGrowthBottom,schurGrowthRight]
    bottomStrip := schurGrowthBottom_strip _ n m
    rightStrip := schurGrowthRight_strip _ n m
    bottomEmpty := by cases n <;> simp [schurGrowthBottom,schurGrowthGrid]
    rightEmpty := by simp [schurGrowthRight,schurGrowthGrid] }

def schurGrowthReadEntries {n m : ℕ} (B : SchurPairedBoundaries n m) : Fin n → Fin m → ℕ :=
  fun i j => schurGrowthRecoveredEntry B.bottom B.right n m i.val j.val

private theorem schurGrowthGrid_eq_of_entries_agree {w v : ℕ → ℕ → ℕ} {n m : ℕ}
    (h : ∀ i<n, ∀ j<m, w i j=v i j) (i j : ℕ) (hi : i≤n) (hj : j≤m) :
    schurGrowthGrid w i j=schurGrowthGrid v i j := by
  cases i with
  | zero => simp [schurGrowthGrid]
  | succ i =>
    cases j with
    | zero => simp [schurGrowthGrid]
    | succ j =>
      simp only [schurGrowthGrid]
      rw [schurGrowthGrid_eq_of_entries_agree h i j (by omega) (by omega),
        schurGrowthGrid_eq_of_entries_agree h i (j+1) (by omega) hj,
        schurGrowthGrid_eq_of_entries_agree h (i+1) j hi (by omega),
        h i (by omega) j (by omega)]
termination_by i+j
decreasing_by all_goals omega

theorem schurGrowthReadEntries_boundaries {n m : ℕ} (w : Fin n → Fin m → ℕ) :
    schurGrowthReadEntries (schurGrowthBoundaries w) = w := by
  funext i j
  change schurGrowthRecoveredEntry (schurGrowthBottom (schurGrowthPad w) n m)
    (schurGrowthRight (schurGrowthPad w) n m) n m i.val j.val = w i j
  rw [schurGrowthRecoveredEntry_of_grid _ _ _ _ _ i.isLt j.isLt]
  simp [schurGrowthPad,i.isLt,j.isLt]

theorem schurGrowthBoundaries_readEntries {n m : ℕ} (B : SchurPairedBoundaries n m) :
    schurGrowthBoundaries (schurGrowthReadEntries B) = B := by
  let w := schurGrowthRecoveredEntry B.bottom B.right n m
  have E (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<m) :
      schurGrowthPad (schurGrowthReadEntries B) i j = w i j := by
    simp [w,schurGrowthPad,schurGrowthReadEntries,hi,hj]
  have H (i j : ℕ) (hi : i≤n) (hj : j≤m) :
      schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) i j =
        schurGrowthReverse B.bottom B.right (n-i) (m-j) :=
    (schurGrowthGrid_eq_of_entries_agree E i j hi hj).trans
      (schurGrowthGrid_of_reverse B.meet B.bottomStrip B.rightStrip
        n m B.bottomEmpty B.rightEmpty i j hi hj)
  apply SchurPairedBoundaries.ext
  · funext j
    change schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) n (m-j) = B.bottom j
    by_cases hj : j≤m
    · rw [H n (m-j) le_rfl (Nat.sub_le ..),Nat.sub_self,
        show m-(m-j)=j by omega,schurGrowthReverse]
    · have Ant (k : ℕ) : Antitone (fun t => B.bottom t k) :=
        antitone_nat_of_succ_le (fun t => (B.bottomStrip t k).2)
      have Hz : B.bottom j=fun _ => 0 := by
        funext k
        have J := Ant k (show m≤j by omega)
        change B.bottom j k ≤ B.bottom m k at J
        rw [B.bottomEmpty] at J
        exact Nat.eq_zero_of_le_zero J
      rw [show m-j=0 by omega,Hz]
      cases n <;> simp [schurGrowthGrid]
  · funext i
    change schurGrowthGrid (schurGrowthPad (schurGrowthReadEntries B)) (n-i) m = B.right i
    by_cases hi : i≤n
    · rw [H (n-i) m (Nat.sub_le ..) le_rfl,Nat.sub_self,
        show n-(n-i)=i by omega]
      cases i with
      | zero => simpa only [schurGrowthReverse] using B.meet
      | succ i => rw [schurGrowthReverse]
    · have Ant (k : ℕ) : Antitone (fun t => B.right t k) :=
        antitone_nat_of_succ_le (fun t => (B.rightStrip t k).2)
      have Hz : B.right i=fun _ => 0 := by
        funext k
        have J := Ant k (show n≤i by omega)
        change B.right i k ≤ B.right n k at J
        rw [B.rightEmpty] at J
        exact Nat.eq_zero_of_le_zero J
      rw [show n-i=0 by omega,Hz,schurGrowthGrid]

/-- The bijection between finite matrices and paired growth boundaries. -/
def schurGrowthBoundaryEquiv (n m : ℕ) :
    (Fin n → Fin m → ℕ) ≃ SchurPairedBoundaries n m where
  toFun := schurGrowthBoundaries
  invFun := schurGrowthReadEntries
  left_inv := schurGrowthReadEntries_boundaries
  right_inv := schurGrowthBoundaries_readEntries

#print axioms schurGrowthBoundaryEquiv

end Nuttall
