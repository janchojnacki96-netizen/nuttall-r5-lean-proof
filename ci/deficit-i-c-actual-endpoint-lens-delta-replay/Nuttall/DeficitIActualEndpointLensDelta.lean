import Nuttall.DeficitIActualEndpointLensGeometry
import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitILensCentralDamping

/-! B43 applied to all three exterior endpoint pieces of the actual
Airy model and to the same chart used by C44 signed phase damping.
The exit shear and the infinite vertical rays are not part of this
lower-triangular jump. -/
namespace Nuttall.DeficitI.ActualEndpointLensDelta

open Complex Metric Set
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensCentralDamping
open Nuttall.DeficitI.ActualEndpointLensGeometry
open scoped Matrix.Norms.Operator

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Exact endpoint jump for a witnessed physical support. The
geometric premises belong to its same inverse certificate; the
exponential premise is C44 at N=1, not a second phase hypothesis. -/
theorem actual_endpoint_support_delta_norm_le
    {a b u h R lam ε σ ρ c₁ C₁ rExit rEnd r s dlo dhi K M : ℝ}
    {Xr L δ Kmax d Pcap q c : ℝ} {χ χ' : ℝ → ℝ}
    {F : ℂ → ℂ} (upper : Bool)
    (hσ : σ=1 ∨ σ= -1) (hρ : 0 < ρ) (hρb : ρ ≤ b)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hExit₀ : 0 < rExit) (hExit : rExit ≤ C₁*ρ) (hEnd : 2*(C₁*ρ) ≤ rEnd)
    (hEndS : rEnd ≤ s) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hU : (10/9:ℝ)*dhi ≤ C₁) (hYS : ((8/9:ℝ)*dlo)⁻¹*s ≤ b)
    (hM : 2*((8/9:ℝ)*dlo)⁻¹*C₁ < M) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    let A := endpointPoint a b σ
    let P := modelSupport ρ c₁ C₁ rExit rEnd upper
    let Φ := centralCurvedPhase a b u h R lam ε χ
    ∀ D : PhysicalEndpointInverseCertificate A F r s dlo dhi K,
      PhysicalCutTubeClearance a δ Kmax d ρ M Pcap (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      (∀ t∈Icc 0 s, D.Z (-(t:ℂ))∈curvedCut b χ) →
      (∀ l∈P, D.Z l∉curvedCut b χ) →
      ‖D.Z (lensRay upper rExit)-A‖=ρ →
      (∀ t∈Icc 0 s, rExit < t → ρ < ‖D.Z (lensRay upper t)-A‖) →
      (∀ l∈P, ‖Complex.exp (-(Φ (D.Z l)))‖ ≤ Real.exp (-(c*ρ^(3/2:ℝ)))) →
      ∀ l∈P, let w := D.Z l
        ‖physicalOuterLensDelta a b d q χ χ' w (Φ w)‖ ≤
          (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
            Real.exp (-(q*c*ρ^(3/2:ℝ))) := by
  intro A P Φ D Htube Hsze hAxis hOff hCircle hAfter hExp l hl w
  obtain ⟨hTube,hNot,hUpper,hLower⟩ :=
    endpoint_support_point_tube_and_tip_distances upper hσ hρ hρb hc₁ hC₁ hsmall hExit₀ hExit hEnd
      hEndS hdlo hdhi hU hYS hM D hAxis hOff hCircle hAfter l hl
  have hDamp : c*ρ^(3/2:ℝ) ≤ (Φ w).re := by
    have H := hExp l hl
    rw [Complex.norm_exp,Complex.neg_re] at H
    exact (neg_le_neg_iff.mp (Real.exp_le_exp.mp H))
  exact physicalOuterLensDelta_norm_le_on_tube
    (a:=a) (b:=b) (Xr:=Xr) (L:=L) (δ:=δ) (Kmax:=Kmax) (d:=d)
    (ρ:=ρ) (M:=M) (P:=Pcap) (q:=q) (aL:=c) (m:=1)
    (χ:=χ) (χ':=χ') (w:=w) (φ:=Φ w) Htube Hsze hL hq hρ zero_lt_one hTube hNot
    (by simpa only [one_mul] using hUpper) (by simpa only [one_mul] using hLower) hDamp

end
end Nuttall.DeficitI.ActualEndpointLensDelta

#print axioms Nuttall.DeficitI.ActualEndpointLensDelta.actual_endpoint_support_delta_norm_le
