import Nuttall.DeficitIActualStoppedHFixedSquareCalendarCaps
import Nuttall.DeficitIActualStoppedHGrowingSquareWallTrimLimit
import Nuttall.DeficitIActualAugmentedSquareWallFrame

namespace Nuttall.DeficitI
open Complex Set Filter Metric Bornology MeasureTheory CurvedRoot TruncatedDeformation
open LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Interval BigOperators Matrix
noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 4096 in
/-- One sufficiently large actual square works for the complete
augmented contour, the pole, and both ordinary horizontal and vertical
cap receipts. The height calendar is chosen only after fixing T.
All quantities use the same literal upper-level stopped row, not
another solution nor an independent choice of cofinal subsequence. -/
theorem actual_stopped_H_eventually_fixed_square_frame_and_limits_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L η B Gcap : ℝ}
    {χ χ₂ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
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
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (MM bank i).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank)) (pole : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let Wp := fun z => (H z).ofLp j/(z-pole)
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E MM RR D Q.C₁ b χ i
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∀ᶠ T : ℝ in atTop,
      0<T ∧ (-T<pole.im ∧ pole.im<T) ∧ (-T<pole.re ∧ pole.re<T) ∧
      (∀ z∈carrier, -T<z.re ∧ z.re<T) ∧
      (∀ y : ℝ, ContinuousAt (fun z => (H z).ofLp j) (cartPoint (-T) y) ∧
        ContinuousAt (fun z => (H z).ofLp j) (cartPoint T y)) ∧
      ∀ {n : ℕ} (Y : Fin (n+2)→ℝ), Y 0 = -T → Y (Fin.last (n+1)) = T →
        pole.im∉range Y →
        (∀ i, Y i≠0 → ∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc (-T) T,
          s≤‖cartPoint x (Y i)-(E false).chart.tip‖ →
          s≤‖cartPoint x (Y i)-(E true).chart.tip‖ →
          ∀ t : ℝ, |t-Y i|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
          ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
        let Flux := fun y : ℝ => graphHorizontal Wp y (-T) T
        let Vel := fun y : ℝ => Wp (cartPoint T y)*I-Wp (cartPoint (-T) y)*I
        (∀ i : Fin (n+1), Tendsto (fun s : ℝ => Flux (Y i.castSucc+s)) (𝓝[>] (0:ℝ))
          (𝓝 (Flux (Y i.castSucc)))) ∧
        (∀ i : Fin (n+1), Tendsto (fun s : ℝ => Flux (Y i.succ-s)) (𝓝[>] (0:ℝ))
          (𝓝 (Flux (Y i.succ)))) ∧
        Tendsto (fun s : ℝ => ∑ i : Fin (n+1), ∫ t in (Y i.castSucc+s)..(Y i.succ-s), Vel t)
          (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, Wp (cartPoint T t)*I) -
            (∫ t in (-T)..T, Wp (cartPoint (-T) t)*I))) := by
  intro ε d ell H Wp A Bad carrier g HT HS hClear hCal hInt hMid hFib hLoc hTips
  have hC (t : Bool) : Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t)
      (E t).chart.Z (D t).Z₁ (sideSign t) := by
    rw [hZ t]
    exact C t
  have hO (tip : Bool) : (E tip).o.re=0 := by
    rw [hOut]
    cases tip <;> simp
  have hRe (tip : Bool) : (E tip).chart.tip.re=a := by
    rw [hTip,cartPoint_re]
  have hGeo := actual_augmented_height_carrier_eventually_inside_square_walls E MM RR D Q.C₁ Lip
    hLip hLipC HS.graph.graph_cont hO hRe pole
  have hRaw := actual_stopped_H_eventually_raw_none_cocompact E Q F F₁ F₂ (fun t => (D t).Z₁)
    q p a b u h R lam d ε ρ δ Kmax M χ c ell hC hρ hSmall hAxis HT hMid
  have hW := actual_stopped_H_eventually_growing_square_wall_continuity_and_ambient E Q F hq τ hX c
    (R₀:=R) ell pole hρ hρb hb hu hh ha hb₂ hDegree HT HS rfl hClear hInt hRaw
  filter_upwards [hGeo,hW,eventually_gt_atTop (|pole.im|),eventually_gt_atTop (|χ 0|+ρ)]
    with T hG hWT hIm hF
  have hTL : -T<χ 0-ρ := by linarith only [hF,neg_le_abs (χ 0)]
  have hTR : χ 0+ρ<T := by linarith only [hF,le_abs_self (χ 0)]
  have hAmb (y : ℝ) : ContinuousAt (fun z => (H z).ofLp j) (cartPoint (-T) y) ∧
      ContinuousAt (fun z => (H z).ofLp j) (cartPoint T y) := by
    constructor
    · simpa only [Bool.false_eq_true,if_false] using (hWT.2 false j).1 y
    · simpa only [if_true] using (hWT.2 true j).1 y
  refine ⟨hWT.1,abs_lt.mp hIm,⟨hG.1,hG.2.1⟩,hG.2.2,hAmb,?_⟩
  intro n Y hBot hTop hPole hRegular Flux Vel
  have hY (i : Fin (n+2)) : Y i≠pole.im := fun he => hPole ⟨i,he⟩
  have hCaps := actual_stopped_H_fixed_square_calendar_caps_of_local_continuity E Q F F₁ F₂ Lchart MM RR hq τ hX c
    hu hh hb hρ hWT.1 ha hb₂ hDegree hDepth hρb hLeft hTL hTR  hχ₁ hχ₁C hχ₂
    hOut hTip hρE D C hZ hRadius hCut hSeed Y pole hY j
    HT HS hClear hCal hInt hFib hLoc hRegular hTips
  have hRwall : Continuous (fun y : ℝ => Wp (cartPoint T y)*I) := by
    simpa only [if_true] using (hWT.2 true j).2
  have hLwall : Continuous (fun y : ℝ => Wp (cartPoint (-T) y)*I) := by
    simpa only [Bool.false_eq_true,if_false] using (hWT.2 false j).2
  have hLim := actual_stopped_H_growing_square_vertical_trim_tendsto E Q F
    q p a b u h R lam d ε ρ χ c ell pole j T Y hBot hTop hRwall hLwall
  exact ⟨hCaps.1,hCaps.2,hLim⟩

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_eventually_fixed_square_frame_and_limits
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L η B Gcap : ℝ}
    {χ χ₂ : ℝ→ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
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
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (MM bank i).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank)) (pole : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let Wp := fun z => (H z).ofLp j/(z-pole)
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E MM RR D Q.C₁ b χ i
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    ∀ᶠ T : ℝ in atTop,
      0<T ∧ (-T<pole.im ∧ pole.im<T) ∧ (-T<pole.re ∧ pole.re<T) ∧
      (∀ z∈carrier, -T<z.re ∧ z.re<T) ∧
      (∀ y : ℝ, ContinuousAt (fun z => (H z).ofLp j) (cartPoint (-T) y) ∧
        ContinuousAt (fun z => (H z).ofLp j) (cartPoint T y)) ∧
      ∀ {n : ℕ} (Y : Fin (n+2)→ℝ), Y 0 = -T → Y (Fin.last (n+1)) = T →
        pole.im∉range Y →
        (∀ i, Y i≠0 → ∀ s>0, ∃ D₀>0, ∃ e>0, ∀ x∈Icc (-T) T,
          s≤‖cartPoint x (Y i)-(E false).chart.tip‖ →
          s≤‖cartPoint x (Y i)-(E true).chart.tip‖ →
          ∀ t : ℝ, |t-Y i|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
          ‖(H (cartPoint x t)).ofLp j‖≤D₀) →
        let Flux := fun y : ℝ => graphHorizontal Wp y (-T) T
        let Vel := fun y : ℝ => Wp (cartPoint T y)*I-Wp (cartPoint (-T) y)*I
        (∀ i : Fin (n+1), Tendsto (fun s : ℝ => Flux (Y i.castSucc+s)) (𝓝[>] (0:ℝ))
          (𝓝 (Flux (Y i.castSucc)))) ∧
        (∀ i : Fin (n+1), Tendsto (fun s : ℝ => Flux (Y i.succ-s)) (𝓝[>] (0:ℝ))
          (𝓝 (Flux (Y i.succ)))) ∧
        Tendsto (fun s : ℝ => ∑ i : Fin (n+1), ∫ t in (Y i.castSucc+s)..(Y i.succ-s), Vel t)
          (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, Wp (cartPoint T t)*I) -
            (∫ t in (-T)..T, Wp (cartPoint (-T) t)*I))) := by
  exact @actual_stopped_H_eventually_fixed_square_frame_and_limits_of_local_continuity
    E Q F F₁ F₂ Lchart MM RR q p hq τ
    hX c a b u h R lam ρ Xr δ Kmax
    M L η B Gcap χ χ₂ U V W hu hh
    hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂ hOut
    hTip hρE dlo dhi D C hZ hRadius hCut hSeed hSmall hAxis
    Lip hLip hLipC pole j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_fixed_square_frame_and_limits

#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_fixed_square_frame_and_limits_of_local_continuity
