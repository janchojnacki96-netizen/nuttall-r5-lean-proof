import Nuttall.DeficitIActualCentralLensGeometry
import Nuttall.DeficitIOuterPhysicalPrefactor

/-! B43 on the actual §9 central arcs, using the independently checked
geometric and signed real-phase certificate on the same central graph. -/

namespace Nuttall.DeficitI.ActualCentralLensDelta

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.LensCentralDamping
open Nuttall.DeficitI.ActualCentralLensGeometry
open scoped Matrix.Norms.Operator

noncomputable section

/-- Uniform §9 exterior lens jump for every actual central displacement
of scale comparable to ρ, including both fixed edges and the convex
blend. B43 is applied to the physical Mellin weight and Szegő
function, with no free upper bounds on those quantities. -/
theorem exists_uniform_actual_central_lens_delta {C E δ X : ℝ}
    (hδ : 0 < δ) (hE : 0 ≤ E) (hX : RightAnchor C E X) :
    ∃ s > 0, ∃ c > 0,
      ∀ {j : GraphParameter}, j∈centralParameterDomain C E δ →
      let p := j.1
      let y := setHeight j
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
      ∀ {εM Kmax d ρ M P L q κ Md : ℝ},
        (H : PhysicalCutTubeClearance (p 0) εM Kmax d ρ M P (curvedCut (p 1) χ)) →
        (D : SzegoLocalTubeData (p 0) (p 1) X L (εM/2) (physicalSzegoDerivativeCap εM)
          (physicalSzegoValueCap εM Kmax) χ (deriv χ) (weightLog d)
          (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d)
          (physicalSzegoGuard (p 0))) →
        0 ≤ L → 0 ≤ q → 0 < ρ → ρ ≤ 1 → ρ ≤ δ*endpointBMin C E →
        0 < κ → Md < M → Md*ρ ≤ s/2 →
        ∀ v : ℝ, κ*ρ ≤ |v| → |v| ≤ Md*ρ →
          let w := cartPoint (χ y+v) y
          ‖physicalOuterLensDelta (p 0) (p 1) d q χ (deriv χ) w (Φ w)‖ ≤ (physicalLensJumpPrefactor εM Kmax L 1/Real.sqrt ρ)*
              Real.exp (-(q*(c*κ)*ρ^(3/2:ℝ))) := by
  obtain ⟨s,hs,c,hc,hcentral⟩ := exists_uniform_actual_central_lens_geometry_clearance hδ hE hX
  refine ⟨s,hs,c,hc,?_⟩
  intro j hj p y χ Φ εM Kmax d ρ M P L q κ Md H D hL hq hρ hρ₁ hρB hκ hMd hScale v hlo hhi w
  obtain ⟨hTube,hOff,hUpper,hLower,hDecay⟩ :=
    hcentral hj (ρ:=ρ) (M:=M) (κ:=κ) (Md:=Md) hρ hρ₁ hρB hκ hMd hScale v hlo hhi
  exact physicalOuterLensDelta_norm_le_on_tube
    (a:=p 0) (b:=p 1) (Xr:=X) (L:=L) (δ:=εM) (Kmax:=Kmax) (d:=d)
    (ρ:=ρ) (M:=M) (P:=P) (q:=q) (aL:=c*κ) (m:=1)
    (χ:=χ) (χ':=deriv χ) (w:=w) (φ:=Φ w) H D hL hq hρ zero_lt_one hTube hOff
    (by simpa only [one_mul] using hUpper) (by simpa only [one_mul] using hLower) hDecay

end
end Nuttall.DeficitI.ActualCentralLensDelta

#print axioms Nuttall.DeficitI.ActualCentralLensDelta.exists_uniform_actual_central_lens_delta
