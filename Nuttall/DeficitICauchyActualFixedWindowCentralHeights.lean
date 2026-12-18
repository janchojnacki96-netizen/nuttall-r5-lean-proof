import Nuttall.DeficitICauchyFixedWindowMiddleCarrier

/-! The actual middle height interval is a genuine compact subinterval
of the physical interior. The weak endpoint bounds on the two axis
anchors come from the existing membership in the actual curved cut. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar

namespace Nuttall.DeficitI

/-- Even if the axis anchor bounds are nonstrict, the fixed width
places the central interval strictly between the two tip heights. -/
theorem d8ActualFixedWindow_centralHeights
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ : ℝ} (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (hLower : -b ≤ (W (-(q.t₀ : ℂ))).im)
    (hUpper : (Z (-(q.t₀ : ℂ))).im ≤ b) (χ : ℝ → ℝ) (right : Bool) :
    let w := d8AxisFixedWidth q;
    let rL := (W (-(q.t₀ : ℂ))).im+4*w;
    let rU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im+4*w;
    (-b) < rL ∧ rL < (-rU) ∧ (-rU) < b := by
  intro w rL rU
  have hw : 0 < w := (d8AxisFixedWidth_admissible q).1
  have H := d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  refine ⟨?_,H.middle_order,?_⟩
  · dsimp only [rL]
    linarith only [hLower,hw]
  · dsimp only [rU]
    rw [d8ConjChart_negativeAxis,Complex.conj_im]
    linarith only [hUpper,hw]

end Nuttall.DeficitI
