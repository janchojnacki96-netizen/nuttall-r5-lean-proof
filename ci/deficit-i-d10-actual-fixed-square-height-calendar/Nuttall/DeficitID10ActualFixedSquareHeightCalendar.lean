import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! A square adds only the two frame heights to the fixed physical
event set. The original marks are never changed while T tends to infinity. -/
namespace Nuttall.DeficitI

open Set Filter
noncomputable section
set_option autoImplicit false

theorem actual_fixed_square_height_calendar_of_marks
    (marks : Finset ℝ) {T : ℝ} (hT : 0<T)
    (hMarks : ∀ y∈marks, y∈Ioo (-T) T) :
    ∃ Y : Fin (marks.card+2) → ℝ,
      Y 0 = -T ∧ Y (Fin.last (marks.card+1)) = T ∧ StrictMono Y ∧
      Set.range Y = ({-T,T} : Set ℝ) ∪ (marks : Set ℝ) ∧
      (∀ i : Fin (marks.card+1),
        (Y i.castSucc+Y i.succ)/2∈Ioo (Y i.castSucc) (Y i.succ) ∧
        Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y)) ∧
      ∀ y∈Ioo (-T) T, y∉marks → y∉Set.range Y := by
  classical
  have hLR : -T<T := by linarith
  have hL : -T∉marks := fun h => (lt_irrefl (-T)) (hMarks (-T) h).1
  have hR : T∉marks := fun h => (lt_irrefl T) (hMarks T h).2
  have hLI : -T∉insert T marks := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hLR.ne,hL⟩
  let s := insert (-T) (insert T marks)
  have hc : s.card=marks.card+2 := by
    calc
      s.card = (insert T marks).card + 1 := Finset.card_insert_of_notMem hLI
      _ = (marks.card + 1) + 1 := congrArg (fun n : ℕ => n + 1)
        (Finset.card_insert_of_notMem hR)
      _ = marks.card + 2 := by omega
  let Y := s.orderEmbOfFin hc
  have hs : (s : Set ℝ) = ({-T,T} : Set ℝ) ∪ (marks : Set ℝ) := by
    ext y
    change y∈insert (-T) (insert T marks) ↔ (y= -T ∨ y=T) ∨ y∈marks
    simp only [Finset.mem_insert,or_assoc]
  have hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks : Set ℝ) :=
    (s.range_orderEmbOfFin hc).trans hs
  have hIncl : Set.range Y ⊆ Icc (-T) T := by
    rw [hRange]
    rintro y (hy|hy)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl
      · exact ⟨le_rfl,hLR.le⟩
      · exact ⟨hLR.le,le_rfl⟩
    · have h := hMarks y hy
      exact ⟨h.1.le,h.2.le⟩
  have hLr : -T∈Set.range Y := by rw [hRange]; exact Or.inl (by simp)
  have hRr : T∈Set.range Y := by rw [hRange]; exact Or.inl (by simp)
  obtain ⟨l,hl⟩ := hLr
  obtain ⟨r,hr⟩ := hRr
  have hBot : Y 0 = -T :=
    le_antisymm ((Y.strictMono.monotone (Fin.zero_le l)).trans_eq hl)
      (hIncl (mem_range_self 0)).1
  have hTop : Y (Fin.last (marks.card+1)) = T :=
    le_antisymm (hIncl (mem_range_self (Fin.last (marks.card+1)))).2
      (by
        rw [← hr]
        exact Y.strictMono.monotone (Fin.le_last r))
  refine ⟨Y,hBot,hTop,Y.strictMono,hRange,?_,?_⟩
  · intro i
    have hI : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    have hY := Y.strictMono hI
    refine ⟨⟨by linarith only [hY],by linarith only [hY]⟩,?_⟩
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨j,rfl⟩
    have hlo : i.castSucc < j := Y.strictMono.lt_iff_lt.mp hy.1
    have hhi : j < i.succ := Y.strictMono.lt_iff_lt.mp hy.2
    change i.val < j.val at hlo
    change j.val < i.val + 1 at hhi
    omega
  · intro y hy h yIn
    rw [hRange] at yIn
    rcases yIn with hm|hm
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with he|he
      · exact hy.1.ne' he
      · exact hy.2.ne he
    · exact h hm

private theorem actual_height_marks_abs_bounded (marks : Finset ℝ) :
    ∃ A : ℝ, 0≤A ∧ ∀ y∈marks, |y|≤A := by
  classical
  induction marks using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨A,hA,hbound⟩ := ih
    refine ⟨max |a| A,hA.trans (le_max_right _ _),?_⟩
    intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl|hy
    · exact le_max_left _ _
    · exact (hbound y hy).trans (le_max_right _ _)

/-- A fixed target off the physical marks stays off the entire moving
calendar on all sufficiently large squares. Both coordinates of that
same target are strictly inside the square. -/
theorem actual_growing_square_height_calendar_of_marks
    (marks : Finset ℝ) (z : ℂ) (hz : z.im∉marks) :
    ∀ᶠ T : ℝ in atTop,
      0<T ∧ (-T<z.im ∧ z.im<T) ∧ (-T<z.re ∧ z.re<T) ∧
      ∃ Y : Fin (marks.card+2) → ℝ,
        Y 0 = -T ∧ Y (Fin.last (marks.card+1)) = T ∧ StrictMono Y ∧
        Set.range Y = ({-T,T} : Set ℝ) ∪ (marks : Set ℝ) ∧
        (∀ i : Fin (marks.card+1),
          (Y i.castSucc+Y i.succ)/2∈Ioo (Y i.castSucc) (Y i.succ) ∧
          Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y)) ∧
        z.im∉Set.range Y := by
  obtain ⟨A,hA,hBound⟩ := actual_height_marks_abs_bounded marks
  refine Filter.eventually_atTop.2 ⟨max A (max |z.im| |z.re|)+1,?_⟩
  intro T hT
  have hLarge : max A (max |z.im| |z.re|)<T := by linarith
  have hAT : A<T := (le_max_left _ _).trans_lt hLarge
  have hZT : max |z.im| |z.re|<T := (le_max_right _ _).trans_lt hLarge
  have hpos : 0<T := hA.trans_lt hAT
  have hzi : z.im∈Ioo (-T) T := abs_lt.mp ((le_max_left _ _).trans_lt hZT)
  have hzr : z.re∈Ioo (-T) T := abs_lt.mp ((le_max_right _ _).trans_lt hZT)
  obtain ⟨Y,hbot,htop,hmono,hRange,hGap,hPole⟩ := actual_fixed_square_height_calendar_of_marks
    marks hpos (fun y hy => abs_lt.mp ((hBound y hy).trans_lt hAT))
  exact ⟨hpos,hzi,hzr,Y,hbot,htop,hmono,hRange,hGap,hPole z.im hzi hz⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_fixed_square_height_calendar_of_marks
#print axioms Nuttall.DeficitI.actual_growing_square_height_calendar_of_marks
