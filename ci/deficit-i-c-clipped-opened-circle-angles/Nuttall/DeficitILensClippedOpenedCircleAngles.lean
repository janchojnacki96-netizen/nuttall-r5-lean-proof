import Nuttall.DeficitILensOwnModelCircleContact
import Nuttall.DeficitILensOpenedRemainderHeight
import Nuttall.DeficitIActualCutCircleFiniteAngles

/-! Finite circle contacts for the explicitly clipped three-piece
opened lip. Each component is a literal model or joined graph,
not a set whose off-circle property is postulated. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensGlobalBlend
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

set_option autoImplicit false

/-- One clipped physical lip, as specified by its two actual
endpoint models and the joined graph between the two seams. -/
def clippedOpenedLipCarrier (q : Scales) (ρ : ℝ) (tip right : Bool)
    (Zown Zopp : ℂ→ℂ) (rOwn endOwn rOpp endOpp : ℝ)
    (joined : ℝ→ℝ) (yL yU : ℝ) : Set ℂ :=
  (Zown '' modelSupport ρ q.c₁ q.C₁ rOwn endOwn (endpointLensUpper tip right)) ∪
    (Zopp '' modelSupport ρ q.c₁ q.C₁ rOpp endOpp (endpointLensUpper (!tip) right)) ∪
    (graphPoint joined '' Icc yL yU)

/-- The opposite model and the entire central graph are excluded by
actual height/radius bounds. Only the certified own endpoint ray
contact can survive on the circle. The two endpoint maps are the
same maps as those in the physical axis seam data. -/
theorem actual_clipped_opened_lip_circle_finite_angles
    {q : Scales} {A B : ℂ} {ZU ZL F F₁ F₂ Z₁ : ℂ→ℂ} {vU wU vL wL : ℝ→ℂ}
    {b TU TL mxU mxL BU BL yL yU l r s width : ℝ} {χ x : ℝ→ℝ}
    (E : CauchyLensEndpointAssemblyData)
    {G : ℂ→ℂ} {R dlo dhi K endOwn rOpp endOpp : ℝ} (tip right : Bool)
    (DOwn : PhysicalEndpointInverseCertificate E.chart.tip G R q.S dlo dhi K)
    (hOwnMap : DOwn.Z=(if tip then ZU else ZL))
    (COpp : Chart q (if tip then B else A) F F₁ F₂ (if tip then ZL else ZU) Z₁
      (sideSign (!tip)))
    (RU : PhysicalInwardRayData (fun t => ZU (-(t:ℂ))) vU wU A 1 TU mxU q.my q.V BU)
    (RL : PhysicalInwardRayData (fun t => ZL (-(t:ℂ))) vL wL B (-1) TL mxL q.my q.V BL)
    (hTip : E.chart.tip=(if tip then A else B)) (hA : A.im=b) (hB : B.im= -b)
    (hTU : q.t₁<TU) (hTL : q.t₁<TL)
    (hyL : yL∈axisHeights q ZL) (hyU : yU∈axisHeights q ZU)
    (hρ₁ : E.ρ<q.my*q.t₀) (hρ₂ : E.ρ<b)
    (hdhi : 0<dhi) (hCsmall : 2*q.c₁≤q.C₁) (hC : 2*dhi≤q.C₁)
    (hDepth : q.V*q.S≤b)
    (hOwnEnd : endOwn≤q.S) (hOwnCut : 2*(q.C₁*E.ρ)≤endOwn)
    (hOppPos : 0<rOpp) (hOppStart : rOpp≤q.C₁*E.ρ)
    (hOppEnd : endOpp≤q.S) (hOppCut : 2*(q.C₁*E.ρ)≤endOpp) :
    ∃ rOwn : ℝ, 0<rOwn ∧ rOwn<q.C₁*E.ρ ∧
      let lip := clippedOpenedLipCarrier q E.ρ tip right (if tip then ZU else ZL) (if tip then ZL else ZU)
        rOwn endOwn rOpp endOpp (joinedPhysical l r s width E.ρ right χ x) yL yU
      (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint E.chart.tip E.o E.ρ) ⁻¹' lip).Finite := by
  obtain ⟨rOwn,hOwn₀,hOwn₁,hOwnCircle⟩ :=
    E.modelSupport_circle_eq_singleton DOwn hdhi q.c₁_pos hCsmall hC hOwnEnd hOwnCut
      (endpointLensUpper tip right)
  refine ⟨rOwn,hOwn₀,hOwn₁,?_⟩
  intro lip
  apply cauchyCircle_finite_contact_angles E.o_unit E.ρ_pos
  have hZ : 0<q.C₁ := by linarith only [hdhi,hC]
  have hOppBall := (modelSupport_connected_disk_guards (endpointLensUpper (!tip) right)
    E.ρ_pos q.c₁_pos hZ hCsmall hOppPos hOppStart hOppCut hOppEnd).1
  have hSep : 2*b≤‖E.chart.tip-(if tip then B else A)‖ := by
    rw [hTip]
    cases tip
    · change 2*b≤‖B-A‖
      have H := Complex.abs_im_le_norm (B-A)
      rw [Complex.sub_im,hA,hB,abs_of_nonpos
        (by linarith only [hρ₂,E.ρ_pos] : -b-b≤0)] at H
      linarith only [H]
    · change 2*b≤‖A-B‖
      have H := Complex.abs_im_le_norm (A-B)
      rw [Complex.sub_im,hA,hB,abs_of_nonneg
        (by linarith only [hρ₂,E.ρ_pos] : 0≤b-(-b))] at H
      linarith only [H]
  apply (finite_singleton (DOwn.Z (lensRay (endpointLensUpper tip right) rOwn))).subset
  intro w hw
  have hSphere : ‖w-E.chart.tip‖=E.ρ := hw.2
  have hLip : w∈clippedOpenedLipCarrier q E.ρ tip right (if tip then ZU else ZL)
      (if tip then ZL else ZU) rOwn endOwn rOpp endOpp
      (joinedPhysical l r s width E.ρ right χ x) yL yU := hw.1
  rw [←hOwnMap] at hLip
  have hm :
    w∈(DOwn.Z '' modelSupport E.ρ q.c₁ q.C₁ rOwn endOwn (endpointLensUpper tip right)) ∪
      ((if tip then ZL else ZU) '' modelSupport E.ρ q.c₁ q.C₁ rOpp endOpp
        (endpointLensUpper (!tip) right)) ∪
      (graphPoint (joinedPhysical l r s width E.ρ right χ x) '' Icc yL yU) := hLip
  rcases hm with (hOwn | ⟨p,hp,rfl⟩) | ⟨y,hy,rfl⟩
  · rw [←hOwnCircle]
    exact ⟨hOwn,hSphere⟩
  · have H := actual_opposite_lip_chart_away_from_circle COpp hSep hDepth (hOppBall hp).1 hρ₂
    exact False.elim ((ne_of_gt H) hSphere)
  · have H := actual_joined_lip_away_from_endpoint_circles (l:=l) (r:=r) (s:=s)
      (width:=width) (χ:=χ) (x:=x) RU RL hA hB hTU hTL hyL hyU hρ₁ hy right
    rw [hTip] at hSphere
    cases tip
    · exact False.elim ((ne_of_gt H.2) hSphere)
    · exact False.elim ((ne_of_gt H.1) hSphere)

/-- A regular angular coordinate is contained in an actual open
subinterval of a single complete turn avoiding every finite
exception. No pointwise value is needed at its deleted nodes. -/
theorem finite_circle_exceptions_open_interval
    {S : Set ℝ} (hS : S.Finite) {θ : ℝ}
    (hθ : θ∈Ioo 0 (2*Real.pi)) (hθS : θ∉S) :
    ∃ ε>0, Ioo (θ-ε) (θ+ε) ⊆ Ioo 0 (2*Real.pi) \ S := by
  have hOpen : IsOpen (Ioo (0:ℝ) (2*Real.pi) \ S) := isOpen_Ioo.sdiff hS.isClosed
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen θ ⟨hθ,hθS⟩
  refine ⟨ε,hε,?_⟩
  intro z hz
  apply hBall
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hz.1],by linarith only [hz.2]⟩

end

#print axioms Nuttall.DeficitI.actual_clipped_opened_lip_circle_finite_angles
#print axioms Nuttall.DeficitI.finite_circle_exceptions_open_interval

end Nuttall.DeficitI
