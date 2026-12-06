import Nuttall.MomentSectorTriangularCut
import Mathlib.Data.Real.Basic

namespace Nuttall

open Matrix

def sectorTriangularSelectedMatrix {n : ℕ} (f : ℤ → ℝ) (row col : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => f (col j-row i)

private theorem sectorTriangularChain_coordinates {n : ℕ} (row col : Fin (n+2) → ℤ)
    (h : ∀ i : Fin (n+1), col i.castSucc = row i.castSucc ∧
      col i.succ = row i.succ ∧ row i.succ = row i.castSucc+1) :
    ∀ i, col i = row i ∧ row i = row 0 + (i.val:ℤ) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    exact ⟨by simpa using (h 0).1, by simp⟩
  | succ i ih =>
    refine ⟨(h i).2.1, ?_⟩
    rw [(h i).2.2,ih.2]
    simp [Nat.cast_add,add_assoc]

/-- Every selected minor reduces to a product of consecutive matched
principal blocks and single entries. This yields nonnegativity; a
positive diagonal assignment makes every factor positive. -/
theorem sectorTriangularSelectedMatrix_det_sign (N : ℕ) (f : ℤ → ℝ)
    (hf : ∀ j, 1 < |j| → f j=0) (hnon : ∀ j, 0≤f j)
    (hprincipal : ∀ n ≤ N, 0 <
      Matrix.det (fun i j : Fin n => f ((j.val:ℤ)-(i.val:ℤ)))) :
    ∀ n ≤ N, ∀ row col : Fin n → ℤ, StrictMono row → StrictMono col →
      0 ≤ (sectorTriangularSelectedMatrix f row col).det ∧
      ((∀ i, 0<f (col i-row i)) → 0 < (sectorTriangularSelectedMatrix f row col).det) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hN row col hr hc
    cases n with
    | zero => simp [sectorTriangularSelectedMatrix]
    | succ n =>
      cases n with
      | zero => simpa [sectorTriangularSelectedMatrix, Matrix.det_fin_one] using
          (show 0≤f (col 0-row 0) ∧ ((∀ i, 0<f (col i-row i)) → 0<f (col 0-row 0))
            from ⟨hnon _,fun h => h 0⟩)
      | succ n =>
        by_cases H : ∀ i : Fin (n+1), col i.castSucc = row i.castSucc ∧
            col i.succ = row i.succ ∧ row i.succ = row i.castSucc+1
        · have C := sectorTriangularChain_coordinates row col H
          have E : sectorTriangularSelectedMatrix f row col =
              (fun i j : Fin (n+2) => f ((j.val:ℤ)-(i.val:ℤ))) := by
            ext i j
            change f (col j-row i) = _
            rw [(C j).1,(C j).2,(C i).2]
            congr 1
            omega
          rw [E]
          exact ⟨(hprincipal _ hN).le,fun _ => hprincipal _ hN⟩
        · have H' := not_forall.mp H
          obtain ⟨i,hi⟩ := H'
          let a := i.val+1
          let b := n+2-a
          have ha : a<n+2 := by dsimp [a]; omega
          have hb : b<n+2 := by dsimp [b,a]; omega
          have hab : a+b=n+2 := by dsimp [b]; omega
          let e : Fin (a+b) ≃ Fin (n+2) := finCongr hab
          let r := row ∘ e
          let c := col ∘ e
          have he (k : Fin (a+b)) : (e k).val=k.val := rfl
          have her : StrictMono r := fun j k hjk => hr (show e j<e k from hjk)
          have hec : StrictMono c := fun j k hjk => hc (show e j<e k from hjk)
          have Hleft (j : Fin a) : e (Fin.castAdd b j) ≤ i.castSucc := by
            change (e (Fin.castAdd b j)).val ≤ i.val
            rw [he]
            change j.val ≤ i.val
            have H := j.isLt
            dsimp [a] at H
            omega
          have Hright (j : Fin b) : i.succ ≤ e (Fin.natAdd a j) := by
            change i.val+1 ≤ (e (Fin.natAdd a j)).val
            rw [he]
            change i.val+1 ≤ a+j.val
            omega
          have HI : i.castSucc < i.succ := by change i.val < i.val+1; omega
          have Hgap : row i.castSucc+1 < col i.succ ∨ col i.castSucc+1 < row i.succ := by
            by_contra! H
            exact hi (sector_no_gap_eq_pair (hr HI) (hc HI) H.1 H.2)
          let M := sectorTriangularSelectedMatrix f row col
          let M' := sectorTriangularSelectedMatrix f r c
          have ES : M'.det = M.det := Matrix.det_submatrix_equiv_self e M
          have Hd : M'.det =
              (M'.submatrix (Fin.castAdd b) (Fin.castAdd b)).det *
              (M'.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
            apply sector_det_of_zero_corner M'
            rcases Hgap with H|H
            · left
              intro j k
              change f (col (e (Fin.natAdd a k))-row (e (Fin.castAdd b j)))=0
              apply hf
              have hj := hr.monotone (Hleft j)
              have hk := hc.monotone (Hright k)
              have hgap' : 1 < col (e (Fin.natAdd a k))-row (e (Fin.castAdd b j)) := by omega
              exact hgap'.trans_le (le_abs_self _)
            · right
              intro j k
              change f (col (e (Fin.castAdd b k))-row (e (Fin.natAdd a j)))=0
              apply hf
              have hj := hr.monotone (Hright j)
              have hk := hc.monotone (Hleft k)
              have hgap' : 1 < -(col (e (Fin.castAdd b k))-row (e (Fin.natAdd a j))) := by omega
              exact hgap'.trans_le (neg_le_abs _)
          let ra := r ∘ Fin.castAdd b
          let ca := c ∘ Fin.castAdd b
          let rb := r ∘ Fin.natAdd a
          let cb := c ∘ Fin.natAdd a
          have Ha := ih a ha (ha.le.trans hN) ra ca
            (fun j k hjk => her (show Fin.castAdd b j<Fin.castAdd b k from hjk))
            (fun j k hjk => hec (show Fin.castAdd b j<Fin.castAdd b k from hjk))
          have Hb := ih b hb (hb.le.trans hN) rb cb
            (fun j k hjk => her (show Fin.natAdd a j<Fin.natAdd a k from Nat.add_lt_add_left hjk a))
            (fun j k hjk => hec (show Fin.natAdd a j<Fin.natAdd a k from Nat.add_lt_add_left hjk a))
          change 0 ≤ M.det ∧ _
          rw [← ES,Hd]
          refine ⟨mul_nonneg Ha.1 Hb.1,fun hp => mul_pos (Ha.2 ?_) (Hb.2 ?_)⟩
          · exact fun i => hp (e (Fin.castAdd b i))
          · exact fun i => hp (e (Fin.natAdd a i))

#print axioms sectorTriangularSelectedMatrix_det_sign

end Nuttall
