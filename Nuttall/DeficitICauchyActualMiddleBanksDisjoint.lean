import Nuttall.DeficitICauchyFixedWindowMiddleCarrier
import Nuttall.DeficitICauchyActualReferenceTameFromChart
import Nuttall.DeficitICauchyActualConjugateUpperTame

/-! The two actual multipart middle banks never meet. The fixed
lower and upper splices retain their proven same-height gaps, and
the actual center has the exact physical offsets ±ρ. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Uniform same-height signed width and actual disjointness for the
two original-height multipart middle graphs. In particular none of
their native parents or subcells can contribute an opposite-bank
node. All height guards and both bank offsets are literal. -/
theorem d8ActualFixedWindow_oppositeMiddle_disjoint
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ : ℝ} (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q W false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let c := fun right y => χ y+sideSign right*ρ
    let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (c right) (gU right)
    let α := min (q.c₁/q.M) 1
    (∀ y ∈ Icc lL (-lU), (2*α)*ρ ≤ G true y-G false y) ∧
      Disjoint (graphPoint (G true) '' Icc lL (-lU)) (graphPoint (G false) '' Icc lL (-lU)) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c G α
  have HL := d8ActualJoinedReference_tamePair_of_chart DL hχL hρ hρ.2
  have HU := d8ActualUpperReference_tamePair_of_chart DU hχU hρ hρ.2
  have hα : 0 < α := HL.2.2.2.1
  have hM (right : Bool) : D8LipMiddleData (gL right) (c right) (gU right) lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  have hLow (y : ℝ) (hy : y ∈ Icc lL rL) :
      (2*α)*ρ ≤ gL true y-gL false y := (HL.2.2.2.2 y hy).1
  have hUp (y : ℝ) (hy : y ∈ Icc (-rU) (-lU)) :
      (2*α)*ρ ≤ gU true y-gU false y := by
    have hu : -y ∈ Icc lU rU :=
      ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    exact (HU.2.2.2.2 (-y) hu).1
  have hGap (y : ℝ) (hy : y ∈ Icc lL (-lU)) : (2*α)*ρ ≤ G true y-G false y := by
    by_cases hL : y ≤ rL
    · have hY : y ∈ Icc lL rL := ⟨hy.1,hL⟩
      have hP : G true y = gL true y := (hM true).restrictions.1 hY
      have hN : G false y = gL false y := (hM false).restrictions.1 hY
      rw [hP,hN]
      exact hLow y hY
    · by_cases hU : (-rU) ≤ y
      · have hY : y ∈ Icc (-rU) (-lU) := ⟨hU,hy.2⟩
        have hP : G true y = gU true y := (hM true).restrictions.2.2 hY
        have hN : G false y = gU false y := (hM false).restrictions.2.2 hY
        rw [hP,hN]
        exact hUp y hY
      · have hY : y ∈ Icc rL (-rU) := ⟨(not_le.mp hL).le,(not_le.mp hU).le⟩
        have hP : G true y = c true y := (hM true).restrictions.2.1 hY
        have hN : G false y = c false y := (hM false).restrictions.2.1 hY
        rw [hP,hN]
        have hAr : α*ρ ≤ ρ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (min_le_right (q.c₁/q.M) 1) hρ.1.le
        change (2*α)*ρ ≤ (χ y+sideSign true*ρ)-(χ y+sideSign false*ρ)
        simp [sideSign]
        linarith only [hAr]
  refine ⟨hGap,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
  have H : graphPoint (G true) s = graphPoint (G false) t := hsz.trans htz.symm
  have hst : s=t := by simpa [graphPoint,Complex.mul_im] using congrArg Complex.im H
  subst t
  have he : G true s = G false s := by simpa [graphPoint,Complex.mul_re] using congrArg Complex.re H
  have hp := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hα) hρ.1).trans_le (hGap s hs)
  linarith only [hp,he]

end Nuttall.DeficitI
