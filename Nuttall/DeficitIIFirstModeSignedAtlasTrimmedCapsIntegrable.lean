import Nuttall.DeficitIIFirstModeSignedAtlasSquareCaps
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow PhysicalCutClearance
open LensPhysicalOrientation
open scoped Topology Interval
noncomputable section

private theorem firstMode_eventually_trimmed_caps_of_mark_integrability
    (W : ℂ → ℂ) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hI : ∀ i : Fin (n+2), ∀ᶠ t : ℝ in 𝓝 (Y i),
      IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      ∀ t∈({Y i.castSucc+δ,Y i.succ-δ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T := by
  apply Filter.eventually_all.2
  intro i
  have hL : Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝 (0 : ℝ)) (𝓝 (Y i.castSucc)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add
      (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)) :
      Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝 0) (𝓝 (Y i.castSucc+0)))
  have hR : Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝 (0 : ℝ)) (𝓝 (Y i.succ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub
      (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)) :
      Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝 0) (𝓝 (Y i.succ-0)))
  filter_upwards [(hL.mono_left nhdsWithin_le_nhds).eventually (hI i.castSucc),
    (hR.mono_left nhdsWithin_le_nhds).eventually (hI i.succ)] with δ hA hB
  intro t ht
  rcases Set.mem_insert_iff.mp ht with he|he
  · rw [he]
    exact hA
  · rw [Set.mem_singleton_iff.mp he]
    exact hB


set_option maxHeartbeats 6000000 in
/-- The trimmed horizontal sides in every band are absolutely
integrable for the literal first-mode row, including when a mark is zero. -/
theorem firstMode_fixed_square_trimmed_caps_integrable
    (stop : D10ActualStoppedContour)
    (MM : Bool → D8StoppedLipParent → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ}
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
    {M : ℝ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) univ)
    (hCenters : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ = ε^8)
    (hOut : ∀ t : Bool, (stop.E t).o = if t then I else -I)
    (hPad : stop.Q.V*(stop.Q.c₁*ε^8) ≤ d8AxisFixedWidth stop.Q)
    (hLen : stop.Q.c₁*ε^8 ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d))
    (hρb : ε^8 < b) (hρR : ε^8 ≤ stop.Q.R) (hρS : stop.Q.U*ε^8 ≤ stop.Q.S)
    (hq : 0 < q) (hp : 0 < p) (hL : 0 ≤ L)
    (hChartRadius : ∀ tip, (stop.E tip).chart.R = stop.Q.S)
    (hCut : ∀ tip, stop.Q.C₁*(stop.E tip).ρ < stop.Q.S)
    (hSeed : ∀ tip k : Bool, ∃ t : ℝ, t ∈ Ioo (-(stop.E tip).chart.R) (stop.E tip).chart.R ∧
      ((stop.E tip).chart.velocity k t).im ≠ 0)
    (hStop : ∀ tip k, ((stop.E tip).collar k).stop < (stop.E tip).chart.R)
    (hMom : FirstModeLiteralMomentZero q p a b d ε χ c)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    {T : ℝ} (hT : 0 ≤ T) (hDepth : stop.Q.V*stop.Q.S ≤ b)
    (hCross : 0 < χ 0-ε^8) (hLeft : a < χ 0-ε^8)
    (hFrameL : -T < χ 0-ε^8) (hFrameR : χ 0+ε^8 < T)
    {n : ℕ} (Y : Fin (n+2) → ℝ)
    (w : ℂ) (hw : ∀ i, Y i ≠ w.im) (j : Fin 2) :
    let PP := d8StoppedArcParents stop.E MM RR
    let A := CauchyPhysicalNativeCells.physicalSource PP
    let Hit := fun (t : ℝ) (j : D8StoppedArcIndex stop.E MM RR) =>
      ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({t} : Set ℝ)).Finite
    let ParentGraph := fun j : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ → ℝ, ∀ z ∈ (d8StoppedContourSource stop.E MM j).closedSource, z.re=x z.im
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ε^8) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
      g false y < χ y ∧ χ y < g true y) →
    (∀ t bank tip i, Hit t ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    ∀ᶠ ζ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      ∀ t∈({Y i.castSucc+ζ,Y i.succ-ζ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => (H (cartPoint x t)).ofLp j/(cartPoint x t-w))
          volume (-T) T := by
  intro PP A Hit ParentGraph Bad ell H yL yU g hMid hMidCont hTurn hParallel hMiddle hAnal
  have CU : Chart stop.Q (stop.E true).chart.tip (stop.F true) (F₁ true) (F₂ true)
      (stop.E true).chart.Z (D true).Z₁ 1 := by
    simpa [hZ,sideSign] using C true
  have CL : Chart stop.Q (stop.E false).chart.tip (stop.F false) (F₁ false) (F₂ false)
      (stop.E false).chart.Z (D false).Z₁ (-1) := by
    simpa [hZ,sideSign] using C false
  have hCenter : ∀ tip : Bool, (stop.E tip).chart.tip.im = if tip then b else -b := by
    intro tip
    cases tip
    · simpa [sideSign] using hTip false
    · simpa [sideSign] using hTip true
  have hMS : ε^8 < M*ε^8 := by
    have hm : 1 < M := (le_max_left _ _).trans_lt hM
    simpa only [one_mul] using mul_lt_mul_of_pos_right hm hρ.1
  apply firstMode_eventually_trimmed_caps_of_mark_integrability (fun z => (H z).ofLp j/(z-w)) T Y
  intro i
  by_cases hi : Y i = 0
  · have hPole : w.im ≠ 0 := fun h0 => hw i (hi.trans h0.symm)
    have hI0 := (firstMode_stopped_H_real_cap_of_selected_middle_band stop c CU CL hCenter hRadius
      hDepth hρb hρ.1 hMS hu hh hd hCross ha hb₂ hDegree hR hLeft hFrameL hFrameR hDX hDC hD₂
      HS hI w hPole j).1
    rw [hi]
    filter_upwards [hI0] with t ht
    simpa only [cartPoint,mul_comm Complex.I] using ht
  · have hlr : -T ≤ T := (neg_nonpos.mpr hT).trans hT
    exact (firstMode_nonreal_flux_of_physical_signed_atlas stop MM RR D C hZ hTip hAxis c hu hh hd
      ha hb₂ hDegree hR hDX hDC hD₂ hI hρ hWidth hTiny hOffset hCentral hSeam
      hlr hi (hw i) j HS hCenters hRadius hOut hPad hLen hM hTube hρb hρR hρS hq hp hL
      hChartRadius hCut hSeed hStop hMom hχ hEnds hEven hRight
      hMid hMidCont hTurn hParallel hMiddle hAnal).2.2

end
end Nuttall.DeficitII
