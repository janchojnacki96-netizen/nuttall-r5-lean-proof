import Nuttall.DeficitIActualStoppedNativeUnifiedHeightEvents
import Nuttall.DeficitID10ActualFixedSquareHeightCalendar
import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar
noncomputable section
set_option autoImplicit false

/-- All native endpoints passed into the underlying calendar remain
marked in the final square and its open strips avoid every such mark.
This uses the endpoint definition of the physical native source. -/
theorem firstMode_native_square_marks_preserve_endpoints
    (G : D10ActualStoppedContour)
    {H marks : Set ℝ} (hSub : H ⊆ marks)
    (hEnd : ∀ j : D8StoppedArcIndex G.E G.N G.R,
      ((d10StoppedSource G.E G.N G.R j).point 0).im ∈ H ∧
      ((d10StoppedSource G.E G.N G.R j).point
        (d8StoppedNativeHeightEndpoint G.E G.N G.R j)).im ∈ H)
    {n : ℕ} (Y : Fin (n+2) → ℝ) {T : ℝ}
    (hRange : Set.range Y = ({-T,T} : Set ℝ) ∪ marks)
    (hGap : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y)) :
    (∀ j : D8StoppedArcIndex G.E G.N G.R,
      ((d10StoppedSource G.E G.N G.R j).point 0).im ∈ marks ∧
      ((d10StoppedSource G.E G.N G.R j).point
        (d8StoppedNativeHeightEndpoint G.E G.N G.R j)).im ∈ marks) ∧
    ∀ i : Fin (n+1), ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), y ∉ marks := by
  refine ⟨fun j => ⟨hSub (hEnd j).1,hSub (hEnd j).2⟩,?_⟩
  intro i y hy hm
  have hr : y ∈ range Y := by rw [hRange]; exact Or.inr hm
  exact Set.disjoint_left.mp (hGap i) hy hr

end
end Nuttall.DeficitII
