import Nuttall.DeficitILensUniformPhysicalEndpointCharts
import Nuttall.DeficitIActualStoppedSameAnchorGraphPreparation
import Nuttall.DeficitILensActualCircleRankGuards
import Nuttall.DeficitICauchyActualUniformOperatorGeometryInputs
import Nuttall.DeficitICauchyActualMiddleCentralCarrier

/-! Choose the actual paired charts, tube width and all fixed
radius caps before the rank, saddle or coefficient. The chosen
chart remains the one used by the downstream native realization. -/

namespace Nuttall.DeficitI

open Complex Set Metric Filter TruncatedDeformation
open LensCommonCollar LensEndpointActualLift LensHorizontalOverlap
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open AnalyticEndpointChart EndpointPositivity

noncomputable section
set_option autoImplicit false

/-- A single positive radius bounded by every member of a fixed
list; the empty case is harmless. -/
private theorem exists_positive_below_actual_caps (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 < x) : ∃ r > 0, ∀ x ∈ xs, r ≤ x := by
  induction xs with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons a xs ih =>
    obtain ⟨r,hr,hR⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨min a r,lt_min (h a (by simp)) hr,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hR x hx)

/-- This is the strict common spatial tube width, not an additional
radius or a condition to impose separately at a realized saddle. -/
def d10ActualUniformTubeWidth (Q : Scales) : ℝ :=
  1 + max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))

theorem d10ActualUniformTubeWidth_gt (Q : Scales) :
    max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < d10ActualUniformTubeWidth Q := by
  unfold d10ActualUniformTubeWidth
  linarith

/-- One common endpoint activation and one positive rank-radius cap.
The cap rExtra is supplied by the already fixed independent upper
bounds (e.g. the two circle theorems and uniform native count).
No contour, wave function, finite event set or coefficient is
selected by this preallocation. The actual two inverse charts are
selected later solely from the same physical parameter. -/
structure D10ActualOuterScales (C E X rExtra : ℝ) where
  Q : Scales
  dlo : ℝ
  dhi : ℝ
  rLift : ℝ
  T : ℝ
  mx : ℝ
  Acc : ℝ
  depth : ℝ
  rPair : ℝ
  rFix : ℝ
  rFix_pos : 0 < rFix
  dlo_pos : 0 < dlo
  dhi_pos : 0 < dhi
  rLift_pos : 0 < rLift
  qR_pos : 0 < Q.R
  V_eq : Q.V = ((8/9:ℝ)*dlo)⁻¹
  U_eq : Q.U = (10/9:ℝ)*dhi
  my_eq : Q.my = dhi⁻¹/4
  C_small : 2*Q.c₁ ≤ Q.C₁
  C_large : 2*dhi ≤ Q.C₁
  t₁_lt_T : Q.t₁ < T
  depth_lo : Q.V*Q.S ≤ depth
  depth_box : depth ≤ endpointBMin C E
  depth_inward : depth ≤ Q.my*(T/2)
  depth_lift : depth ≤ rLift^2/(2*(1+Q.V/Q.my))
  cap_extra : rFix ≤ rExtra
  cap_pair : rFix ≤ rPair
  cap_bottom : rFix ≤ endpointBMin C E
  cap_center : rFix ≤ d8MiddleNormalizedHeightMargin C Q*endpointBMin C E
  cap_operator : rFix ≤ d8OperatorRhoMax Q
  cap_outward : rFix ≤ (if 0 < mx then actualStoppedOutwardAxisRadius mx Q.V Q.K else 1)
  cap_at_zero :
    ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      rFix ≤ closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 0-p 0
  pair_radius :
    ∀ ρ ∈ Ioc 0 rPair, ρ ∈ Ioc 0 Q.ρmax ∧ Q.c₁*ρ/Q.m ≤ mx*Q.t₀/2
  charts :
    ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
    ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∃ D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) Q.R Q.S dlo dhi Q.K,
      let A := supportTip p σ
      let L := supportChart p σ
      let γ := fun t : ℝ => D.Z (-(t:ℂ))
      let v := fun t : ℝ => -D.Z₁ (-(t:ℂ))
      let w := fun t : ℝ => D.Z₂ (-(t:ℂ))
      Chart Q A (fun z => L (z-A)) (fun z => deriv L (z-A))
        (fun z => deriv (deriv L) (z-A)) D.Z D.Z₁ σ ∧
      (∀ t ∈ Icc Q.t₀ Q.t₁, graphPoint (supportCut p X) (D.Z (-(t:ℂ))).im = D.Z (-(t:ℂ))) ∧
      PhysicalInwardRayData γ v w A σ T mx Q.my Q.V Acc ∧
      (∃ G : PhysicalInwardGraphCertificate γ v w A σ T mx Q.my Q.V Acc,
        ∀ y ∈ Icc 0 (Q.my*(T/2)), L (D.Z (-(G.index y:ℂ))-A) = -(G.index y:ℂ)) ∧
      (∀ v ∈ ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
        coverL (supportH p σ) (supportKappa σ) v^3 = -(3/4:ℂ)*supportPhase p σ v) ∧
      (∀ ξ ∈ closedBall (0:ℂ) Q.R, 0 < (chartQ (supportH p σ) ξ).re)

set_option maxHeartbeats 3200000 in
theorem exists_d10_actual_outerScales {C E X rExtra : ℝ}
    (hE : 0 ≤ E) (hAnchor : RightAnchor C E X) (hExtra : 0 < rExtra) :
    Nonempty (D10ActualOuterScales C E X rExtra) := by
  obtain ⟨Q,dlo,dhi,rLift,T,mx,Acc,depth,rPair,hR,hdlo,hdhi,hrLift,hrPair,_,hV,hU,hmy,
    _,hSmall,hLarge,hT,hLow,hBox,hDepth,hLift,hPair,hCharts⟩ :=
    exists_uniform_same_Q_actual_endpoint_charts (C:=C) hE (show (0:ℝ)<1 from zero_lt_one)
  obtain ⟨s,hs,hGraph⟩ := exists_same_anchor_closedZero_preparation hE hAnchor
  let bmin := endpointBMin C E
  let center := d8MiddleNormalizedHeightMargin C Q*bmin
  let outward := if 0<mx then actualStoppedOutwardAxisRadius mx Q.V Q.K else 1
  have hbmin : 0 < bmin := endpointBMin_pos hE
  have hc : 0 < center := mul_pos (d8MiddleNormalizedHeightMargin_pos C Q) hbmin
  have ho : 0 < outward := by
    dsimp only [outward]
    split
    · rename_i hmx
      exact actualStoppedOutwardAxisRadius_pos hmx Q.V_pos Q.K_nonneg
    · exact zero_lt_one
  obtain ⟨r,hr,hCap⟩ := exists_positive_below_actual_caps
    [rExtra,rPair,bmin,center,d8OperatorRhoMax Q,outward,s] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact hExtra
      · exact hrPair
      · exact hbmin
      · exact hc
      · exact d8OperatorRhoMax_pos Q
      · exact ho
      · exact hs)
  refine ⟨⟨Q,dlo,dhi,rLift,T,mx,Acc,depth,rPair,r,hr,hdlo,hdhi,hrLift,hR,hV,hU,hmy,
    hSmall,hLarge,hT,hLow,hBox,hDepth,hLift,hCap _ (by simp),hCap _ (by simp),
    hCap bmin (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl True.intro))),
    hCap center (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))),
    hCap _ (by simp),hCap _ (by simp [outward]),
    ?_,hPair,fun hp σ hσ => hCharts hAnchor hp σ hσ⟩⟩
  intro p hp
  obtain ⟨_,_,_,_,_,_,_,hS⟩ := hGraph hp
  exact (hCap s (by simp)).trans hS

theorem D10ActualOuterScales.eventually_radius_below_cap {C E X rExtra : ℝ}
    (A : D10ActualOuterScales C E X rExtra) :
    ∀ᶠ n : ℕ in atTop, 1/(Real.log (n:ℝ))^2 < A.rFix :=
  eventually_log_radius_lt_chart_radius A.rFix_pos

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d10ActualUniformTubeWidth_gt
#print axioms Nuttall.DeficitI.exists_d10_actual_outerScales
#print axioms Nuttall.DeficitI.D10ActualOuterScales.eventually_radius_below_cap
