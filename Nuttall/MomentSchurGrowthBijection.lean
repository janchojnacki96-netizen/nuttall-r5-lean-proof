import Nuttall.MomentSchurGrowthGrid
import Nuttall.MomentSchurGrowthReverse

namespace Nuttall

def schurGrowthBottom (w : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ → ℕ → ℕ :=
  fun j => schurGrowthGrid w n (m-j)

def schurGrowthRight (w : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ → ℕ → ℕ :=
  fun i => schurGrowthGrid w (n-i) m

/-- Recover the label of an original cell using reversed grid indices. -/
def schurGrowthRecoveredEntry (bottom right : ℕ → ℕ → ℕ) (n m : ℕ) (i j : ℕ) : ℕ :=
  let R := schurGrowthReverse bottom right
  let a := n-(i+1)
  let b := m-(j+1)
  schurGrowthEntry (R (a+1) b) (R a (b+1)) (R a b)

theorem schurGrowthReverse_of_grid (w : ℕ → ℕ → ℕ) (n m i j : ℕ)
    (hi : i≤n) (hj : j≤m) :
    schurGrowthReverse (schurGrowthBottom w n m) (schurGrowthRight w n m) i j =
      schurGrowthGrid w (n-i) (m-j) := by
  cases i with
  | zero => simp [schurGrowthReverse,schurGrowthBottom]
  | succ i =>
    cases j with
    | zero => simp [schurGrowthReverse,schurGrowthRight]
    | succ j =>
      have A : n-i = n-(i+1)+1 := by omega
      have B : m-j = m-(j+1)+1 := by omega
      rw [schurGrowthReverse]
      rw [schurGrowthReverse_of_grid w n m (i+1) j hi (by omega),
        schurGrowthReverse_of_grid w n m i (j+1) (by omega) hj,
        schurGrowthReverse_of_grid w n m i j (by omega) (by omega)]
      rw [A,B,schurGrowthGrid]
      exact (schurGrowthUndo_update (w (n-(i+1)) (m-(j+1)))
        (schurGrowthGrid_h_edge w _ _) (schurGrowthGrid_v_edge w _ _)).1
termination_by i+j
decreasing_by all_goals omega

theorem schurGrowthRecoveredEntry_of_grid (w : ℕ → ℕ → ℕ) (n m i j : ℕ)
    (hi : i<n) (hj : j<m) :
    schurGrowthRecoveredEntry (schurGrowthBottom w n m) (schurGrowthRight w n m) n m i j =
      w i j := by
  let a := n-(i+1)
  let b := m-(j+1)
  have hA : n-(a+1)=i := by dsimp [a]; omega
  have hB : m-(b+1)=j := by dsimp [b]; omega
  have hA' : n-a=i+1 := by dsimp [a]; omega
  have hB' : m-b=j+1 := by dsimp [b]; omega
  change schurGrowthEntry
    (schurGrowthReverse (schurGrowthBottom w n m) (schurGrowthRight w n m) (a+1) b)
    (schurGrowthReverse (schurGrowthBottom w n m) (schurGrowthRight w n m) a (b+1))
    (schurGrowthReverse (schurGrowthBottom w n m) (schurGrowthRight w n m) a b) = w i j
  rw [schurGrowthReverse_of_grid w n m (a+1) b (by dsimp [a]; omega) (by dsimp [b]; omega),
    schurGrowthReverse_of_grid w n m a (b+1) (by dsimp [a]; omega) (by dsimp [b]; omega),
    schurGrowthReverse_of_grid w n m a b (by dsimp [a]; omega) (by dsimp [b]; omega),
    hA,hA',hB,hB',schurGrowthGrid]
  exact (schurGrowthUndo_update (w i j) (schurGrowthGrid_h_edge w i j)
    (schurGrowthGrid_v_edge w i j)).2

/-- The locally recovered cell entries produce the same diagram when
propagated forward. No dominance or reality of the weights is used. -/
theorem schurGrowthGrid_of_reverse {bottom right : ℕ → ℕ → ℕ}
    (h0 : bottom 0=right 0)
    (hb : ∀ j, schurGrowthInterlaces (bottom (j+1)) (bottom j))
    (hr : ∀ i, schurGrowthInterlaces (right (i+1)) (right i))
    (n m : ℕ) (hb0 : bottom m=fun _ => 0) (hr0 : right n=fun _ => 0)
    (i j : ℕ) (hi : i≤n) (hj : j≤m) :
    schurGrowthGrid (schurGrowthRecoveredEntry bottom right n m) i j =
      schurGrowthReverse bottom right (n-i) (m-j) := by
  cases i with
  | zero =>
    simp only [schurGrowthGrid,Nat.sub_zero]
    exact (schurGrowthReverse_zero_h h0 hb hr hr0 _).symm
  | succ i =>
    cases j with
    | zero =>
      simp only [schurGrowthGrid,Nat.sub_zero]
      exact (schurGrowthReverse_zero_v h0 hb hr hb0 _).symm
    | succ j =>
      have A : n-i = n-(i+1)+1 := by omega
      have B : m-j = m-(j+1)+1 := by omega
      rw [schurGrowthGrid]
      rw [schurGrowthGrid_of_reverse h0 hb hr n m hb0 hr0 i j (by omega) (by omega),
        schurGrowthGrid_of_reverse h0 hb hr n m hb0 hr0 i (j+1) (by omega) hj,
        schurGrowthGrid_of_reverse h0 hb hr n m hb0 hr0 (i+1) j hi (by omega),
        A,B]
      exact schurGrowthReverse_inner_reconstruct h0 hb hr (n-(i+1)) (m-(j+1))
termination_by i+j
decreasing_by all_goals omega

#print axioms schurGrowthRecoveredEntry_of_grid
#print axioms schurGrowthGrid_of_reverse

end Nuttall
