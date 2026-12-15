import Nuttall.DeficitIIFirstModeNonrealStrictExteriorAmbient
import Nuttall.DeficitIIFirstModeRegularDiskGeometryReceipt

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow PhysicalCutClearance
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The nonreal stopped first-mode row is locally bounded at every
non-tip point, on the same literal outside and inside evaluators. -/
theorem firstMode_stopped_H_nonreal_nontip_ambient
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ} {W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate
      (stop.E tip).chart.tip (Lc tip) stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (LensHorizontalOverlap.sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hTip : ∀ tip, (stop.E tip).chart.tip.im = LensHorizontalOverlap.sideSign tip*b)
    (hAxis : ∀ tip r, r ∈ Icc 0 stop.Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ)
    (c : Fin p → ℂ) (hu : 0 < u) (hh : 0 < h) (hd : 0 < d)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hR : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hDX : ∀ s ∈ Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ s) s)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ : ε^8 ∈ Ioc 0 stop.Q.ρmax) (hWidth : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ε^8)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ε^8)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ε^8))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true)
    {w : ℂ} (hIm : w.im ≠ 0) (j : Fin 2) {M : ℝ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (hCenters : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ = ε^8)
    (hOut : ∀ t : Bool, (stop.E t).o = if t then I else -I)
    (hPad : stop.Q.V*(stop.Q.c₁*ε^8) ≤ d8AxisFixedWidth stop.Q)
    (hLen : stop.Q.c₁*ε^8 ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d))
    (hNT : ∀ tip : Bool, w ≠ (stop.E tip).chart.tip)
    (hρb : ε^8 < b) (hρR : ε^8 ≤ stop.Q.R) (hρS : stop.Q.U*ε^8 ≤ stop.Q.S)
    (hq : 0 < q)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ε^8) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
      g false y < χ y ∧ χ y < g true y) →
    ∃ B₀ ≥ 0, ∀ᶠ z in 𝓝 w, z ∉ range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖ ≤ B₀ := by
  intro ell H yL yU g hMid hMidCont
  by_cases hOutD : ∀ t : Bool, (stop.E t).ρ < ‖w-(stop.E t).chart.tip‖
  · exact firstMode_stopped_H_nonreal_strict_exterior_ambient stop D C hZ hTip hAxis c hu hh hd
      ha hb₂ hDegree hR HS hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral hSeam
      hIm j hCenters hRadius hOut hPad hLen hM hTube hOutD hMid hMidCont
  · push_neg at hOutD
    obtain ⟨tip,hInside⟩ := hOutD
    let s := ‖w-(stop.E tip).chart.tip‖
    have hs : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (hNT tip))
    have hsρ : s ≤ ε^8 := by
      rw [← hRadius tip]
      exact hInside
    let lower := !tip
    have hCircle : ‖w-cartPoint a (if !lower then b else -b)‖=s := by
      dsimp only [s,lower]
      cases tip <;> rw [hCenters] <;> rfl
    have hM₁ : 1 < M := (le_max_left _ _).trans_lt hM
    have hDom : physicalCutTube (curvedCut b χ) (M*ε^8) ⊆ firstModeLogDomain d := hTube
    obtain ⟨hRef,hIm',hA,hB,hLog,hOther⟩ :=
      firstMode_regular_disk_geometry_receipt stop lower hs hsρ hρb hM₁ hEnds
        hCenters hRadius hCircle hDom
    have CU : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true)
        (D true).Z (D true).Z₁ 1 := by
      have HC := C true
      rw [hCenters true] at HC
      simpa only [if_true,LensHorizontalOverlap.sideSign] using HC
    exact firstMode_stopped_H_ambient_at_regular_physical_disk stop hq stop.Q CU c lower j
      hs hsρ hρb hM₁ hρR hρS HS hEven hCircle hRef hu hd hIm' hA hB hLog
      hχ hEnds hRight hDX hDC hD₂ hI hOther

end
end Nuttall.DeficitII
