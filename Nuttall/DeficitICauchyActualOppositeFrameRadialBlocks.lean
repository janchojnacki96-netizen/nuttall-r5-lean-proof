import Nuttall.DeficitILensPhysicalOrientation
import Nuttall.DeficitICauchyNativeFrameSeparatedCell
import Nuttall.DeficitICauchyLensAddedOppositeFrame

/-! The true original D27 frame at one tip versus any native cell of
the actual added profile at the opposite tip. The whole outward ray is
included, with its genuine affine measure and orientation. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualOppositeFrame_radialCell_blocks
    (E : CauchyLensEndpointAssemblyData)
    {q : Scales} {A₀ : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {b ρ K : ℝ} (tip bank : Bool)
    (D : Chart q A₀ F F₁ F₂ Z Z₁ (sideSign tip))
    (hA : A₀.im = sideSign tip*b) (hE : E.chart.tip.im = (-sideSign tip)*b)
    (hout : 0 ≤ (-sideSign tip)*E.o.im)
    (hReach : E.radialReach ≤ b) (hDepth : q.V*q.S ≤ b)
    (hρ : 0 < ρ) (hρE : E.ρ = ρ) (hρgap : ρ ≤ q.V*(q.S-q.upper))
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (hPhys : A.closedSource ⊆
      (Z ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tip bank)) ''
        Icc (q.C₁*ρ) q.upper)
    (hK : 1 ≤ K) (hm : m ≤ K*ρ) (k : CauchyLensEndpointPiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K*E.C ∧ ‖U‖ ≤ K*E.C ∧
      CauchyEndpointBlockRep (E.analyticSource k).support A.support
        (E.analyticSource k).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource k).support
        A.point (E.analyticSource k).point (E.analyticSource k).tangent τ U := by
  apply E.separated_nativeCell_blocks J hρ hρE hK hm k _ hσ hτ
  intro z hz w hw
  have hz' : z ∈ E.closedEnvelope := Or.inr (mem_iUnion_of_mem k hz)
  obtain ⟨r,hr,hEq⟩ := hPhys hw
  have hEq' : Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tip bank) r) = w := hEq
  rw [norm_sub_rev z w,← hEq']
  exact hρgap.trans (E.added_opposite_gap tip bank D hA hE hout hReach hDepth hρ.le hr hz')

end Nuttall.DeficitI
