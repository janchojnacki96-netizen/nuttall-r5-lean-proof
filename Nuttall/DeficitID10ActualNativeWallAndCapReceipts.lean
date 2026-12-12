import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitID10ActualClosedMiddleDisplacement
import Nuttall.DeficitIActualStoppedHCalendarBoundsFromClosedZero
import Nuttall.DeficitIActualStoppedHGrowingSquareWalls

/-! The three ordinary B927 calendar-continuity/envelope fields on
one retained J and a literal coefficient. No period, native boundary
W, local holomorphy, marked levels or finite fibres are used here. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensEndpointActualLift
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog HomogeneousRow
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 3600000 in
/-- Per-coefficient wall continuity, nonreal ordinary local envelope,
and tip half-power envelope, on the very same stopped row. The input
raw integrability may be supplied by the literal-moment continuation:
it is not an extra nonvanishing assumption. -/
theorem D10ActualNativeGeometry.wall_and_cap_receipts_of_raw_density
    {C₀ E₀ X ρ R₀ speed count dlo dhi δ Kmax M L : ℝ} {Q : Scales}
    {P : PhaseParameterVector} {circle : Bool→ℝ} {q m : ℕ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count P circle)
    (hE₀ : 0≤E₀) (hX : RightAnchor C₀ E₀ X) (hP : P∈saddleParamDomain C₀ E₀)
    (hq : 0<q) (τ : ℝ) (hτ : 0<Real.pi*Real.exp (4*τ)) (c : Fin m→ℂ)
    (hDegree : (q:ℝ)*(P 5)=(m:ℝ))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<P 1) (hDepth : Q.V*Q.S≤P 1)
    (hSmall : 2*Q.c₁≤Q.C₁) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))<M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hδ : 0<δ) (hL : 0≤L) :
    let a := P 0
    let b := P 1
    let u := P 2
    let h := P 3
    let R := P 4
    let lam := P 5
    let χ := supportCut P X
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hτ)⁻¹
    let d := 4*(q:ℝ)*ε
    let E := J.contour.E
    let ell := upperVerticalGConstant a u h R lam ε
    let H := J.contour.H q m a b u h R lam d ε ρ χ ell c
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ k : Fin 2, ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      ContinuousAt (fun z => (H z).ofLp k) (cartPoint (-T) t) ∧
        ContinuousAt (fun z => (H z).ofLp k) (cartPoint T t)) ∧
    (∀ (k : Fin 2) (l r y s : ℝ), y≠0 → 0<s →
      ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
        s≤‖cartPoint x y-(E false).chart.tip‖ →
        s≤‖cartPoint x y-(E true).chart.tip‖ →
        ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
        ‖(H (cartPoint x t)).ofLp k‖≤D₀) ∧
    (∀ (k : Fin 2) (tip : Bool), ∃ r>0, ∃ K≥0, ∀ w∈Metric.ball (E tip).chart.tip r,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp k‖≤K*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) := by
  intro a b u h R lam χ ε d E ell H HT HS hClear hInt
  let F (tip : Bool) := J.contour.F tip
  let F₁ (tip : Bool) := d10FrameDeriv P tip (E tip).chart.tip
  let F₂ (tip : Bool) := d10FrameSecond P tip (E tip).chart.tip
  let Z₁ (tip : Bool) := (J.frame tip).D.Z₁
  have DP := (saddleParamDomain_inputs hE₀ hP).1
  have hh : 0 < P 3 := by
    by_contra! hNot
    have hn := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ)≤4) DP.u_pos.le) hNot
    linarith only [DP.b_sq,sq_pos_of_pos DP.b_pos,hn]
  have hC (tip : Bool) : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (Z₁ tip) (sideSign tip) := by
    change Chart Q (J.frame tip).E.chart.tip
      (d10FrameMap P tip (J.frame tip).E.chart.tip) (d10FrameDeriv P tip (J.frame tip).E.chart.tip)
      (d10FrameSecond P tip (J.frame tip).E.chart.tip)
      (J.frame tip).E.chart.Z (J.frame tip).D.Z₁ (sideSign tip)
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).C
  have hAxis (tip : Bool) (s : ℝ) (hs : s ∈ Icc 0 Q.S) :
      (E tip).chart.Z (-(s:ℂ)) ∈ curvedCut b χ := by
    change (J.frame tip).E.chart.Z (-(s:ℂ)) ∈ curvedCut (P 1) (supportCut P X)
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).axisCut s hs
  have hTip (tip : Bool) : (E tip).chart.tip = cartPoint a (if tip then b else -b) := by
    rw [show (E tip).chart.tip=d8CircleCenter (P 0) (P 1) tip from (J.frame tip).center]
    cases tip <;> apply Complex.ext <;>
      simp [a,b,d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.add_re,
        Complex.add_im,Complex.mul_re,Complex.mul_im]
  obtain ⟨_,_,hG⟩ := exists_same_anchor_closedZero_preparation hE₀ hX
  obtain ⟨_,_,_,hEvenClosed,hχ₁,hχ₁C,hχ₂,_⟩ := hG hP
  have hEven (y : ℝ) (hy : y ∈ Ioo (-b) b) : χ (-y)=χ y :=
    hEvenClosed y ⟨hy.1.le,hy.2.le⟩
  obtain ⟨hOrder,hMid⟩ := J.closed_middle_height_and_displacement hDepth hρ
  have hRaw := actual_stopped_H_eventually_raw_none_cocompact E Q F F₁ F₂ Z₁
    q m a b u h R lam d ε ρ δ Kmax M χ c ell hC hρ.1 hSmall hAxis HT hMid
  have hW := actual_stopped_H_eventually_growing_square_wall_continuity_and_ambient
    E Q F hq τ hτ c (R₀:=R) ell (0:ℂ)
    hρ.1 hρb DP.b_pos DP.u_pos hh DP.a_eq DP.b_sq hDegree HT HS rfl hClear hInt hRaw
  have hEnv := actual_stopped_H_calendar_bounds_from_closedZero_of_local_continuity
    E Q F F₁ F₂ Z₁ hq τ hτ c (u:=u) (h:=h) (R:=R) (lam:=lam) (P:=P)
    hE₀ hX hP rfl rfl rfl hC hTip (fun tip => (J.frame tip).radius)
    (fun tip => (J.frame tip).orientation) hρ hρb hSmall DP.u_pos hρR hρS hM
    hPad hWidth hOrder hAxis hEven hχ₁ hχ₁C hχ₂ hδ hL ell HT HS hClear hInt hMid
  refine ⟨?_,hEnv.1,?_⟩
  · intro k
    filter_upwards [hW] with T hWT
    intro t
    change
      ContinuousAt (fun z => (d8ActualStoppedH E Q F q m (P 0) (P 1) (P 2)
        (P 3) R (P 5) d ε ρ χ c ell z).ofLp k) (cartPoint (-T) t) ∧
      ContinuousAt (fun z => (d8ActualStoppedH E Q F q m (P 0) (P 1) (P 2)
        (P 3) R (P 5) d ε ρ χ c ell z).ofLp k) (cartPoint T t)
    exact ⟨by simpa only [Bool.false_eq_true,ite_false] using (hWT.2 false k).1 t,
      by simpa only [ite_true] using (hWT.2 true k).1 t⟩
  · intro k tip
    obtain ⟨r,hr,K,hK,hAt⟩ := hEnv.2 tip
    exact ⟨r,hr,K,hK,fun w hw hOff => hAt w hw hOff k⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.wall_and_cap_receipts_of_raw_density
