import Nuttall.DeficitIActualStoppedHNonrealFrameOppositeCaps
import Nuttall.DeficitICauchyActualStoppedHRealMiddleSlice
import Nuttall.DeficitICauchyActualStoppedHRealMiddleBand

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
open LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Interval Matrix
noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
/-- Both cap limits used by the fixed-square physical exhaustion come
from the ordinary height limit of the same weighted stopped row at
each actual calendar height. Nonreal heights, including the two square
walls, use the finite-fibre dominated limit. At zero the actual
four-pane band gives the full ordinary limit. There is no sequence to
select or strengthen. -/
theorem actual_stopped_H_fixed_square_calendar_caps_of_local_continuity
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
    let flux := fun y : ℝ => graphHorizontal (fun z => (H z).ofLp j/(z-pole)) y (-T) T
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
    (∀ i : Fin (n+1), Tendsto (fun s : ℝ => flux (Y i.castSucc+s)) (𝓝[>] (0:ℝ))
       (𝓝 (flux (Y i.castSucc)))) ∧
    (∀ i : Fin (n+1), Tendsto (fun s : ℝ => flux (Y i.succ-s)) (𝓝[>] (0:ℝ))
       (𝓝 (flux (Y i.succ)))) := by
  intro ε d ell H flux A Bad HT HS hClear hCal hInt hFib hLoc hRegular hTips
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
  have hFlux (y : ℝ) : flux y =
      ∫ x in (-T)..T, (H (cartPoint x y)).ofLp j/(cartPoint x y-pole) := by
    unfold flux graphHorizontal
    apply intervalIntegral.integral_congr
    intro x _
    simp only [cartPoint,mul_comm Complex.I]
  have hAll (i : Fin (n+2)) : Tendsto flux (𝓝 (Y i)) (𝓝 (flux (Y i))) := by
    by_cases hy : Y i=0
    · have hp : pole.im≠0 := fun he => hPole i (hy.trans he.symm)
      have hχ0 : ContinuousAt χ 0 := (hχ₁ 0 ⟨neg_lt_zero.mpr hb,hb⟩).continuousAt
      obtain ⟨s,hs,hMid,hBand,hRail,hTest⟩ := d8ActualStoppedH_exists_real_middle_flux_band
        E Q hCU hCL (ρ:=ρ) (p:=pole) (hCenter true) (hCenter false)
        hDepth hρb hχ0 hLeft hFrameL hFrameR hp
      have h0 : (0:ℝ)∈Ioo (-s) s := ⟨neg_lt_zero.mpr hs,hs⟩
      rw [hy]
      exact (d8ActualStoppedH_real_middle_horizontal_flux_tendsto_of_local_continuity E Q F hq τ hX c
        hu hh hb hρ h0 ha hb₂ hDegree hBand hCenter hρE hMid
        (fun y hy => (hRail y hy).1) (fun y hy => (hRail y hy).2.1) (fun y hy => (hRail y hy).2.2)
         hχ₁ hχ₁C hχ₂ HT HS pole hTest rfl hClear hCal hInt j).2
    · have hLR : -T≤T := by linarith only [hT]
      have h := (actual_stopped_H_nonreal_frame_opposite_caps_cancel E Q F MM RR
        q p a b u h R lam d ε ρ χ c ell hOut hTip D C hZ hRadius hCut hSeed
        hLR hy (hPole i) j hFib hLoc (hRegular i hy) hTips).1
      have hFluxEq : flux =
          (fun t : ℝ => ∫ x in (-T)..T, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)) :=
        funext hFlux
      rw [hFluxEq]
      exact h
  constructor
  · intro i
    have hs : Continuous (fun s : ℝ => Y i.castSucc+s) := by fun_prop
    have hS : Tendsto (fun s : ℝ => Y i.castSucc+s) (𝓝[>] (0:ℝ)) (𝓝 (Y i.castSucc)) := by
      simpa only [add_zero] using (hs.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hAll i.castSucc).comp hS
  · intro i
    have hs : Continuous (fun s : ℝ => Y i.succ-s) := by fun_prop
    have hS : Tendsto (fun s : ℝ => Y i.succ-s) (𝓝[>] (0:ℝ)) (𝓝 (Y i.succ)) := by
      simpa only [sub_zero] using (hs.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hAll i.succ).comp hS

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_fixed_square_calendar_caps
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
    let flux := fun y : ℝ => graphHorizontal (fun z => (H z).ofLp j/(z-pole)) y (-T) T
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
    (∀ i : Fin (n+1), Tendsto (fun s : ℝ => flux (Y i.castSucc+s)) (𝓝[>] (0:ℝ))
       (𝓝 (flux (Y i.castSucc)))) ∧
    (∀ i : Fin (n+1), Tendsto (fun s : ℝ => flux (Y i.succ-s)) (𝓝[>] (0:ℝ))
       (𝓝 (flux (Y i.succ)))) := by
  exact @actual_stopped_H_fixed_square_calendar_caps_of_local_continuity
    E Q F F₁ F₂ Lchart MM RR q p hq τ
    hX c a b u h R lam ρ Xr δ Kmax
    M L η B Gcap T χ χ₂ U V W hu
    hh hb hρ hT ha hb₂ hDegree hDepth hρb hLeft hFrameL hFrameR
    hχ₁ hχ₁C hχ₂ hOut hTip hρE dlo dhi D C hZ hRadius
    hCut hSeed n Y pole hPole j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_calendar_caps

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_calendar_caps_of_local_continuity
