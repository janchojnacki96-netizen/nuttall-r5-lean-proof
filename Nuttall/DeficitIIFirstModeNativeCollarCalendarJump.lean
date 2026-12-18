import Nuttall.DeficitIIFirstModeNativeCollarSignedJump
import Nuttall.DeficitIIFirstModeNativeCollarPointModelSupport
import Nuttall.DeficitIIFirstModeRefinedEndpointRegularHeightGuards
import Nuttall.DeficitIIFirstModeEndpointModelImageAnalyticGuards
import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe
import Nuttall.DeficitIIFirstModeEndpointActualCollarAngularSamples
import Nuttall.DeficitIIFirstModeActualCollarInteriorModelChart
import Nuttall.DeficitILensNativeTurnAngularSelection

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar LowerEndpointGraph
open LensActualEndpointSupport LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Signed native collar jump with pointwise domain and exterior conditions supplied by the actual common atlas. -/
theorem firstMode_native_collar_signed_jump_of_calendar
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (hProbe : ∀ s, Tendsto (probe s) lProbe (𝓝[>] (0:ℝ)))
    (G : D10ActualStoppedContour) (F₁ F₂ : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip right : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z = Lc (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false ≤ d8ActualStoppedLensSeam G.E G.Q true)
    (hZ : (G.E tip).chart.Z = D.Z)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count) (s : ℝ)
    (hρ : 0 < (G.E tip).ρ) (hρb : (G.E tip).ρ < b) (hDepth : G.Q.V*G.Q.S ≤ b)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hStop : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*(G.E tip).ρ) (hCap : G.Q.C₁*(G.E tip).ρ < G.Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ Complex.slitPlane, D.Z l ∉ curvedCut b χ)
    (hAnalytic : AnalyticOnNhd ℂ Lc (ball (0:ℂ) G.Q.R))
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : 0 < dhi) (hDhi : 2*dhi ≤ G.Q.C₁)
    (hTiny : G.Q.V*(2*(G.Q.C₁*(G.E tip).ρ)) < G.Q.my*G.Q.t₀)
    (hTips : 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hOpp : (G.E (!tip)).ρ < b)
    (stop : Bool → Bool → ℝ)
    (hTurn : 2*(G.Q.C₁*(G.E tip).ρ) ≤ G.Q.S)
    (hStopS : stop tip right ≤ G.Q.S) (hStopLo : 2*(G.Q.C₁*(G.E tip).ρ) ≤ stop tip right)
    (hStopY : (D.Z (lensHorizontal (G.Q.c₁*(G.E tip).ρ) (endpointLensUpper tip right)
      (stop tip right))).im = d8ActualStoppedLensSeam G.E G.Q tip)
    {gL gC gU : ℝ → ℝ} {eL eR e₀ e₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      (G.E tip).ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL gC gU eL eR e₀ e₁)
    (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights G.E G.Q.C₁ (G.E tip).ρ G.Q.c₁ stop ⊆ marks)
    (h0 : (0:ℝ) ∈ marks)
    {Xr L η B K M : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*(G.E tip).ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hUpperLo : 2*(G.Q.C₁*(G.E tip).ρ) ≤ G.Q.upper) (hUpperHi : G.Q.upper ≤ G.Q.S)
    (hTube : G.Q.V*(2*G.Q.C₁) < M) (hb : 0 < b)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let k := endpointLensUpper tip right
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inl (tip,.inr (some k)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let P := (G.E tip).collar k
    let w := A.point s
    let H := firstModeStoppedH G q p a b u h R lam d ε (G.E tip).ρ χ c ell
    let Raw := fun f : Bool => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if f then (if right then some false else none) else (if right then none else some true)) w
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w
      (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
    s ∈ A.support → s ∈ Ioo 0 P.len →
    (∀ z ∈ A.closedSource, z ∈ curvedCut b χ → z.im ∈ marks) →
    w.im ∉ marks →
    Raw true = d8RowMul (Raw false) (1+Δ) ∧
    ∀ f : Bool, ∀ k : Fin 2,
      Tendsto (fun t => (H (d10StoppedProbe circle kind (if f then 1 else -1) (probe f t) j s)).ofLp k) lProbe (𝓝 ((Raw f).ofLp k)) := by
  intro k j A P w H Raw Δ hs hsI hContact hY
  have hz : w ∈ A.closedSource := subset_closure ⟨s,hs,rfl⟩
  have hPar : j.1 = actualEndpointProfileParent tip right none := rfl
  obtain ⟨hIm,hOut,hBand⟩ := firstMode_refined_endpoint_point_regular_height_guards
    G.E G.Q G.N G.R tip right D C hF hZ rfl hdhi hDhi hSmall hTiny hTips hDepth hOpp
    stop hTurn hStopS hStopLo hStopY N hStop none marks hMarks j hPar hY h0 hz
  have hM := firstMode_actual_native_collar_point_mem_model_support G tip right D hZ i s hStop hs
  have hK : w ∉ curvedCut b χ := fun h => hY (hContact _ hz h)
  have hStart : P.start ≤ G.Q.C₁*(G.E tip).ρ :=
    ((P.curveIndex_mem (Ioo_subset_Icc_self hsI)).1.trans
      (P.curveIndex_mem (Ioo_subset_Icc_self hsI)).2).trans_eq hStop
  obtain ⟨_,hDom⟩ := firstMode_endpoint_model_image_analytic_guards D C HS hAxis k hρ hSmall
    P.start_pos hStart hUpperLo hUpperHi hTube hA hb hDepth hEnds hM hK
  exact firstMode_native_collar_signed_probe_jump probe hProbe G F₁ F₂ q p a b u h R lam d ε
    χ c ell tip right D C hF hOrder hZ circle kind i s hρ hρb hDepth hA hStop hCap hχ hEnds
    hCutSlit hAnalytic HS hd hu hI hs hsI hBand hOut hIm hDom

end
end Nuttall.DeficitII
