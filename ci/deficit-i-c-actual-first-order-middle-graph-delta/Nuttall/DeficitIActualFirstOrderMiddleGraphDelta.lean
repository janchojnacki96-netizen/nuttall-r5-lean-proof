import Nuttall.DeficitIActualMiddleGraphAdmission
import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitICauchyActualMiddleCentralCarrier

/-! Apply the true central Delta estimate to the original-height
middle carrier without changing Q, the physical right anchor, the
saddle, or the fixed first-order Mellin radius. The individual
relative displacements are explicit carrier receipts. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open LensCommonCollar LensHorizontalOverlap TruncatedDeformation CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog OuterPhysicalPrefactor
open LensCentralDamping
open scoped Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 3500000 in
/-- The fixed-rank middle-graph estimate, factored from its
uniform choice of the two positive constants. -/
def ActualFirstOrderMiddleGraphDelta
    (C E X : ℝ) (Q : Scales) (s cM : ℝ) : Prop :=
    let δc := d8MiddleNormalizedHeightMargin C Q
    let α := min (Q.c₁/Q.M) 1
    let β := max (Q.c₁/Q.m) 1
      ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
      ∀ (n : ℕ), 0<n → 1≤Real.log (n:ℝ) →
      let ρ := 1/(Real.log (n:ℝ))^2
      ∀ {δ Kmax d Pcap L M l r : ℝ} {g : ℝ → ℝ},
        PhysicalCutTubeClearance (p 0) δ Kmax d ρ M Pcap (curvedCut (p 1) χ) →
        SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
          (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
          (physicalCutTube (curvedCut (p 1) χ) (M*ρ)) (physicalWeightLogDomain d)
          (physicalSzegoGuard (p 0)) →
        0≤L → ρ≤δc*endpointBMin C E → β<M → β * ρ ≤ s / 2 →
        Icc l r ⊆ Icc (-(p 1)+Q.my*Q.t₀) (p 1-Q.my*Q.t₀) →
        (∀ y∈Icc l r, α * ρ ≤ abs (g y-χ y) ∧ abs (g y-χ y) ≤ β * ρ) →
        ∀ w∈graphPoint g '' Icc l r,
          ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w (Φ w)‖ ≤
            (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
            Real.exp (-((n:ℝ)*cM*ρ^(3/2:ℝ)))

set_option maxHeartbeats 950000 in
/-- Apply the existing B43 theorem only after the physical point
and the signed phase have been fixed. -/
private theorem actual_middle_delta_of_geometric_receipt
    {a b X δ Kmax d ρ M P L n cM : ℝ} {χ : ℝ→ℝ} {Φ : ℂ→ℂ} {w : ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (HS : SzegoLocalTubeData a b X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hL : 0 ≤ L) (hn : 0 ≤ n) (hρ : 0 < ρ)
    (hG : w∈physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ ∧
      ρ ≤ ‖w-cartPoint a b‖ ∧ ρ ≤ ‖w-cartPoint a (-b)‖ ∧
      cM*ρ^(3/2:ℝ) ≤ (Φ w).re) :
    ‖physicalOuterLensDelta a b d n χ (deriv χ) w (Φ w)‖ ≤
      (physicalLensJumpPrefactor δ Kmax L 1/Real.sqrt ρ)*
        Real.exp (-(n*cM*ρ^(3/2:ℝ))) := by
  obtain ⟨⟨hTube,hOff⟩,hU,hLw,hDecay⟩ := hG
  exact physicalOuterLensDelta_norm_le_on_tube
    (a:=a) (b:=b) (Xr:=X) (L:=L) (δ:=δ) (Kmax:=Kmax) (d:=d)
    (ρ:=ρ) (M:=M) (P:=P) (q:=n) (aL:=cM) (m:=1)
    (χ:=χ) (χ':=deriv χ) (w:=w) (φ:=Φ w) HT HS hL hn hρ zero_lt_one hTube hOff
    (by simpa only [one_mul] using hU) (by simpa only [one_mul] using hLw) hDecay

set_option maxHeartbeats 1800000 in
theorem exists_uniform_actual_firstOrder_middle_graph_delta
    {C E X : ℝ} (Q : Scales) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ s>0, ∃ cM>0, ActualFirstOrderMiddleGraphDelta C E X Q s cM := by
  obtain ⟨s,hs,cM,hc,HG⟩ := exists_uniform_actual_middle_graph_geometry Q hE hX
  refine ⟨s,hs,cM,hc,?_⟩
  unfold ActualFirstOrderMiddleGraphDelta
  intro δc α β p hp χ Φ n hn hnlog ρ δ Kmax d Pcap L M l r g HT HS hL hρB hM hScale hBand hOffset w hw
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hlog : 0<Real.log (n:ℝ) := zero_lt_one.trans_le hnlog
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos hlog)
  have hρ₁ : ρ≤1 := (div_le_one (sq_pos_of_pos hlog)).mpr
    (by nlinarith only [hnlog,sq_nonneg (Real.log (n:ℝ)-1)])
  have hG : w∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) \ curvedCut (p 1) χ ∧
      ρ ≤ ‖w-cartPoint (p 0) (p 1)‖ ∧ ρ ≤ ‖w-cartPoint (p 0) (-(p 1))‖ ∧
      cM*ρ^(3/2:ℝ) ≤ (Φ w).re :=
    HG (p:=p) hp (ρ:=ρ) (M:=M) (l:=l) (r:=r) (g:=g)
      hρ hρ₁ hρB hM hScale hBand hOffset w hw
  exact actual_middle_delta_of_geometric_receipt
    (Φ:=Φ) HT HS hL hnR.le hρ hG

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_uniform_actual_firstOrder_middle_graph_delta
