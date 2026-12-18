import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Mathlib.Order.Fin.Tuple

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot
noncomputable section

/-- Insert the same two artificial frame sides around the ordered
actual native sections in one regular band. Every intermediate edge
retains its genuine native fragment label (or the auxiliary K label),
and the resulting ordered face indices may be used without assuming
any wall in a foreign band. -/
theorem actual_stopped_ordered_band_attach_fixed_frame
    {ι : Type*} [Fintype ι] (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {b : ℝ} {χ : ℝ→ℝ}
    {n : ℕ} {lo hi xL xR : ℝ} (hLR : xL<xR)
    (x : Fin n→ℝ→ℝ)
    (hX : ∀ i, ContinuousOn (x i) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun i => x i y)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Carrier := (⋃ j, (A j).closedSource) ∪ curvedCut b χ
    (∀ z∈Carrier, xL<z.re ∧ z.re<xR) →
    (∀ i y, y∈Ioo lo hi → cartPoint (x i y) y∈Carrier) →
    let X := Fin.cons (fun _ : ℝ => xL) (Fin.snoc x (fun _ : ℝ => xR))
    X 0=(fun _ => xL) ∧ X (Fin.last (n+1))=(fun _ => xR) ∧
    (∀ i : Fin n, X i.castSucc.succ = x i) ∧
    (∀ e, ContinuousOn (X e) (Ioo lo hi)) ∧
    (∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) ∧
    (∀ e y, y∈Ioo lo hi → e≠0 → e≠Fin.last (n+1) → cartPoint (X e y) y∈Carrier) := by
  intro A Carrier hFrame hEdge X
  have hEnd : (Fin.last n).succ=Fin.last (n+1) := Fin.ext rfl
  have hZero : X 0=(fun _ => xL) := Fin.cons_zero _ _
  have hLast : X (Fin.last (n+1))=(fun _ => xR) := by
    rw [←hEnd]
    simp only [X,Fin.cons_succ,Fin.snoc_last]
  have hMid (i : Fin n) : X i.castSucc.succ = x i := by
    simp only [X,Fin.cons_succ,Fin.snoc_castSucc]
  have hWithin (i : Fin n) (y : ℝ) (hy : y∈Ioo lo hi) : xL<x i y ∧ x i y<xR := by
    have h := hFrame _ (hEdge i y hy)
    simpa only [cartPoint_re] using h
  refine ⟨hZero,hLast,hMid,?_,?_,?_⟩
  · intro e
    by_cases he0 : e=0
    · rw [he0,hZero]
      exact continuousOn_const
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he0
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
    · rw [hMid]
      exact hX i
    · rw [hEnd,hLast]
      exact continuousOn_const
  · intro y hy
    let Y : Fin (n+1)→ℝ := Fin.snoc (fun i : Fin n => x i y) xR
    have hY : StrictMono Y := by
      intro e f hef
      rcases Fin.eq_castSucc_or_eq_last e with ⟨i,rfl⟩|rfl
      · rcases Fin.eq_castSucc_or_eq_last f with ⟨j,rfl⟩|rfl
        · simpa only [Y,Fin.snoc_castSucc] using (hOrder y hy) (show i<j from hef)
        · simpa only [Y,Fin.snoc_castSucc,Fin.snoc_last] using (hWithin i y hy).2
      · exact ((not_lt_of_ge (Fin.le_last f)) hef).elim
    have hLY (j : Fin (n+1)) : xL<Y j := by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
      · simpa only [Y,Fin.snoc_castSucc] using (hWithin i y hy).1
      · simpa only [Y,Fin.snoc_last] using hLR
    have hEq : (fun e => X e y)=Fin.cons xL Y := by
      funext e
      by_cases he0 : e=0
      · rw [he0,hZero,Fin.cons_zero]
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he0
      rw [Fin.cons_succ]
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
      · simpa only [Y, Fin.snoc_castSucc] using (congrFun (hMid i) y)
      · simpa only [Y, Fin.snoc_last, hEnd] using (congrFun hLast y)
    rw [hEq]
    exact Fin.strictMono_cons.mpr ⟨hLY,hY⟩
  · intro e y hy he0 heLast
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero he0
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩|rfl
    · rw [hMid]
      exact hEdge i y hy
    · exact False.elim (heLast hEnd)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_ordered_band_attach_fixed_frame
