import Nuttall.DeficitIActualCentralLensDelta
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
open LensCentralDamping ActualCentralLensDelta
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

set_option maxHeartbeats 4000000 in
theorem exists_uniform_actual_firstOrder_middle_graph_delta
    {C E X : ℝ} (Q : Scales) (hE : 0≤E) (hX : RightAnchor C E X) :
    ∃ s>0, ∃ cM>0, ActualFirstOrderMiddleGraphDelta C E X Q s cM := by
  let δc := d8MiddleNormalizedHeightMargin C Q
  let α := min (Q.c₁/Q.M) 1
  have hδc : 0<δc := d8MiddleNormalizedHeightMargin_pos C Q
  have hM0 : 0<Q.M := by unfold Scales.M; positivity [Q.U_pos,Q.μ_pos]
  have hα : 0<α := lt_min (div_pos Q.c₁_pos hM0) zero_lt_one
  obtain ⟨s,hs,c,hc,H⟩ := exists_uniform_actual_central_lens_delta hδc hE hX
  refine ⟨s,hs,c*α,mul_pos hc hα,?_⟩
  unfold ActualFirstOrderMiddleGraphDelta
  intro δc' α' β' p hp χ Φ n hn hnlog ρ δ Kmax d Pcap L M l r g HT HS hL hρB hM hScale hBand hOffset w hw
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hlog : 0<Real.log (n:ℝ) := zero_lt_one.trans_le hnlog
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos hlog)
  have hρ₁ : ρ≤1 := (div_le_one (sq_pos_of_pos hlog)).mpr
    (by nlinarith only [hnlog,sq_nonneg (Real.log (n:ℝ)-1)])
  obtain ⟨y,hy,rfl⟩ := hw
  let j : GraphParameter := (p,y/(p 1))
  obtain ⟨hj,hY⟩ := d8ActualMiddleHeight_in_centralParameterDomain Q hE hp (hBand hy)
  have hEq : setHeight j = y := hY
  obtain ⟨hLo,hHi⟩ := hOffset y hy
  have HC := H (j:=j) hj (εM:=δ) (Kmax:=Kmax) (d:=d) (ρ:=ρ) (M:=M)
    (P:=Pcap) (L:=L) (q:=(n:ℝ)) (κ:=α') (Md:=β')
  have HD := HC HT HS hL hnR.le hρ hρ₁ hρB hα hM hScale
  have hBound := HD (g y-χ y) hLo hHi
  change ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ)
      (cartPoint (χ (setHeight j)+(g y-χ y)) (setHeight j))
      (Φ (cartPoint (χ (setHeight j)+(g y-χ y)) (setHeight j)))‖ ≤ _ at hBound
  rw [hEq,show χ y+(g y-χ y)=g y by ring] at hBound
  simpa only [graphPoint,cartPoint] using hBound

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_uniform_actual_firstOrder_middle_graph_delta
