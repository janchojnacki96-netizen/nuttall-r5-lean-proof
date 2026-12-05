import Nuttall.DiscreteMinorRowSums
import Nuttall.DiscreteMinorRowDifferences

namespace Nuttall

open scoped BigOperators

private def discreteInitialMatrix {k p : ℕ} (f : ℕ → Fin k → ℝ)
    (hp : p ≤ k) (v : Fin p → ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j => f (v i) (Fin.castLE hp j))

/-- The discrete analogue of the initial-Wronskian sign criterion for
one fixed family. Positive consecutive-row determinants in the initial
columns force positivity at every increasing selection of rows. -/
theorem det_pos_of_discrete_initial_minors (k N : ℕ)
    (f : ℕ → Fin k → ℝ)
    (hsolid : ∀ (p : ℕ) (hp : p ≤ k), 0 < p → ∀ a : ℕ, a+p ≤ N →
      0 < (discreteInitialMatrix f hp (fun i => a+i.val)).det)
    (u : Fin k → ℕ) (hu : StrictMono u) (huN : ∀ i, u i < N) :
    0 < (Matrix.of (fun i j => f (u i) j)).det := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    have hN : 0 < N := by have H := huN 0; omega
    have hc (x : ℕ) (hx : x < N) : 0 < f x 0 := by
      have H := hsolid 1 (by omega) (by decide) x (by omega)
      simpa [discreteInitialMatrix, Matrix.det_fin_one] using H
    let b (x : ℕ) (j : Fin k) := f x j.succ/f x 0
    let g (x : ℕ) (j : Fin k) := b (x+1) j-b x j
    have hsolid_g : ∀ (p : ℕ) (hp : p ≤ k), 0 < p → ∀ a : ℕ, a+p ≤ N-1 →
        0 < (discreteInitialMatrix g hp (fun i => a+i.val)).det := by
      intro p hp hp₀ a ha
      have ha' : a+(p+1) ≤ N := by omega
      let F := discreteInitialMatrix f (Nat.succ_le_succ hp)
        (fun i : Fin (p+1) => a+i.val)
      let d (i : Fin (p+1)) := f (a+i.val) 0
      let B : Matrix (Fin (p+1)) (Fin (p+1)) ℝ := Matrix.of (fun i j => F i j/d i)
      have hd (i : Fin (p+1)) : 0 < d i := hc _ (by have := i.isLt; omega)
      have hB : 0 < B.det := (det_row_normalized_pos_iff F d hd).2
        (hsolid (p+1) (Nat.succ_le_succ hp) (by omega) a ha')
      have hB₀ (i : Fin (p+1)) : B i 0 = 1 := by
        change f (a+i.val) 0/d i = 1
        exact div_self (hd i).ne'
      rw [det_first_column_one_eq_det_adjacent_rows B hB₀] at hB
      have he : discreteInitialMatrix g hp (fun i => a+i.val) =
          Matrix.of (fun i j : Fin p => B i.succ j.succ-B i.castSucc j.succ) := by
        ext i j
        have hcast : Fin.castLE (Nat.succ_le_succ hp) j.succ =
            (Fin.castLE hp j).succ := Fin.ext rfl
        simp [discreteInitialMatrix,B,F,d,g,b,hcast,Nat.add_assoc]
      exact he ▸ hB
    have hpos : ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i < u (Fin.last k)) →
        0 < (Matrix.of (fun i j => b (x i+1) j-b (x i) j)).det := by
      intro x hx hxe
      exact ih (N-1) g hsolid_g x hx
        (fun i => by have h₁ := hxe i; have h₂ := huN (Fin.last k); omega)
    have hDiff := det_selected_row_differences_pos b u hu hpos
    let A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of (fun i j => f (u i) j)
    let d (i : Fin (k+1)) := f (u i) 0
    let B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ := Matrix.of (fun i j => A i j/d i)
    have hd (i : Fin (k+1)) : 0 < d i := hc _ (huN i)
    have hB₀ (i : Fin (k+1)) : B i 0 = 1 := by
      change f (u i) 0/d i = 1
      exact div_self (hd i).ne'
    have hB : 0 < B.det := by
      rw [det_first_column_one_eq_det_adjacent_rows B hB₀]
      exact hDiff
    exact (det_row_normalized_pos_iff A d hd).1 hB

#print axioms det_pos_of_discrete_initial_minors

end Nuttall
