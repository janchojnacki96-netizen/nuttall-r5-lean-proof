import Nuttall.DeficitIActualStoppedHFixedSquareCalendarCaps
import Nuttall.DeficitIActualStoppedHFixedSquareCapIntegrability
import Nuttall.DeficitICauchyActualStoppedHRealMiddleSlice

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
open LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Interval Matrix
noncomputable section

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
/-- Install the literal integrable horizontal caps on the same
physical fixed square and common calendar. The real and nonreal
event neighborhoods are the already verified physical results;
no dominated-convergence proof or alternate stopped row is repeated. -/
theorem actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L η B Gcap T : ℝ}
    {χ χ₂ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hT : 0<T)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hLeft : a<χ 0-ρ) (hFrameL : -T<χ 0-ρ) (hFrameR : χ 0+ρ<T)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hρE : ∀ t, (E t).ρ=ρ)
    {dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip
      (Lchart t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (sideSign t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
      ((E t).chart.velocity k s).im≠0)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (pole : ℂ) (hPole : ∀ e, Y e≠pole.im) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ i, Y i≠0 → ∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc (-T) T,
      s≤‖cartPoint x (Y i)-(E false).chart.tip‖ →
      s≤‖cartPoint x (Y i)-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-Y i|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∀ᶠ ζ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      ∀ t∈({Y i.castSucc+ζ,Y i.succ-ζ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => (H (cartPoint x t)).ofLp j/(cartPoint x t-pole))
          volume (-T) T := by
  intro ε d ell H A Bad HT HS hClear hCal hInt hFib hLoc hRegular hTips
  apply actual_stopped_H_fixed_square_caps_eventually_intervalIntegrable E Q F
    q p a b u h R lam d ε ρ χ c ell pole j T Y
  intro i
  by_cases hy : Y i=0
  · have hp : pole.im≠0 := fun he => hPole i (hy.trans he.symm)
    have hCenter (t : Bool) : (E t).chart.tip.im=if t then b else -b := by
      rw [hTip t,cartPoint_im]
    have hCU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
        (E true).chart.Z (D true).Z₁ 1 := by
      rw [hZ true]
      exact C true
    have hCL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
        (E false).chart.Z (D false).Z₁ (-1) := by
      rw [hZ false]
      exact C false
    have hχ0 : ContinuousAt χ 0 := (hχ₁ 0 ⟨neg_lt_zero.mpr hb,hb⟩).continuousAt
    obtain ⟨s,hs,hMid,hBand,hRail,hTest⟩ := d8ActualStoppedH_exists_real_middle_flux_band
      E Q hCU hCL (ρ:=ρ) (p:=pole) (hCenter true) (hCenter false)
      hDepth hρb hχ0 hLeft hFrameL hFrameR hp
    have h0 : (0:ℝ)∈Ioo (-s) s := ⟨neg_lt_zero.mpr hs,hs⟩
    have hLocal := (d8ActualStoppedH_real_middle_horizontal_flux_tendsto_of_local_continuity E Q F hq τ hX c
      hu hh hb hρ h0 ha hb₂ hDegree hBand hCenter hρE hMid
      (fun y hy => (hRail y hy).1) (fun y hy => (hRail y hy).2.1) (fun y hy => (hRail y hy).2.2)
      hχ₁ hχ₁C hχ₂ HT HS pole hTest rfl hClear hCal hInt j).1
    rw [hy]
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
    simpa only [cartPoint,mul_comm Complex.I] using hLocal t ht
  · have hLR : -T≤T := by linarith only [hT]
    exact (actual_stopped_H_nonreal_frame_flux_and_intervalIntegrable E Q F MM RR
      q p a b u h R lam d ε ρ χ c ell hOut hTip D C hZ hRadius hCut hSeed
      hLR hy (hPole i) j hFib hLoc (hRegular i hy) hTips).2.2

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4096 in
/-- Compatibility entry point. The real seam already supplies the needed
interior graph continuity from the derivative hypothesis. -/
theorem actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L η B Gcap T : ℝ}
    {χ χ₂ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hT : 0<T)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hLeft : a<χ 0-ρ) (hFrameL : -T<χ 0-ρ) (hFrameR : χ 0+ρ<T)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hρE : ∀ t, (E t).ρ=ρ)
    {dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip
      (Lchart t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (sideSign t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
      ((E t).chart.velocity k s).im≠0)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (pole : ℂ) (hPole : ∀ e, Y e≠pole.im) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ i, Y i≠0 → ∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc (-T) T,
      s≤‖cartPoint x (Y i)-(E false).chart.tip‖ →
      s≤‖cartPoint x (Y i)-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-Y i|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∀ᶠ ζ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      ∀ t∈({Y i.castSucc+ζ,Y i.succ-ζ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => (H (cartPoint x t)).ofLp j/(cartPoint x t-pole))
          volume (-T) T := by
  exact @actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable_of_local_continuity
    E Q F F₁ F₂ Lchart MM RR q p hq τ
    hX c a b u h R lam ρ Xr δ Kmax
    M L η B Gcap T χ χ₂ U V W hu
    hh hb hρ hT ha hb₂ hDegree hDepth hρb hLeft hFrameL hFrameR
    hχ₁ hχ₁C hχ₂ hOut hTip hρE dlo dhi D C hZ hRadius
    hCut hSeed n Y pole hPole j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable_of_local_continuity
