import Nuttall.DeficitIIFirstModeEndpointOrdinaryOnWholeSquareBand
import Nuttall.DeficitIIFirstModePhysicalSquareFrame

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot TruncatedDeformation
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Supply the endpoint branch of the native ordinary-band condition on the complete open height interval, using the same assigned inverse throughout. -/
theorem firstMode_physical_square_frame_endpoint_ordinary
    (G : D10ActualStoppedContour)
    (F₁ F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : ∀ tip, Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, G.F tip z=L tip (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame G D G.Q.C₁ b χ marks pole T)
    (hZ : ∀ tip, (D tip).Z = (G.E tip).chart.Z)
    (hρ : ρ ∈ Ioc 0 G.Q.ρmax) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : ∀ tip, 0 < dhi tip)
    (hRad : ∀ tip, (G.E tip).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier G.E false bank ∪ d8StoppedCollarCarrier G.E true bank) ∪
        ⋃ j, (G.N bank j).closedSource))
    (hAxis : ∀ tip, ∀ t ∈ Icc 0 G.Q.S, (G.E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ tip right, let s := stop tip right;
      2*(G.Q.C₁*ρ) ≤ s ∧ s ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam G.E G.Q tip)
    (hCollar : ∀ t right, ((G.E t).collar (endpointLensUpper t right)).stop = G.Q.C₁*ρ)
    (hEntrance : ∀ tip right, let s := ((G.E tip).collar (endpointLensUpper tip right)).start;
      0 ≤ s ∧ s ≤ G.Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(G.E tip).chart.tip‖ = ρ)
    (gL cMid gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (cMid right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (midData : ∀ right, D8LipMiddleData (gL right) (cMid right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    (hMarks : actualEndpointProfileEndpointHeights G.E G.Q.C₁ ρ G.Q.c₁ stop ⊆ (marks : Set ℝ))
    (h0 : (0:ℝ) ∈ marks)
    (hCutClosed : IsClosed (curvedCut b χ))
    (hContact : ∀ j, ∀ z ∈ (d10StoppedSource G.E G.N G.R j).closedSource,
      z ∈ curvedCut b χ → z.im ∈ marks)
    (hDhi : ∀ tip, 2*dhi tip ≤ G.Q.C₁)
    (hTiny : G.Q.V*(2*(G.Q.C₁*ρ)) < G.Q.my*G.Q.t₀)
    (hTips : ∀ tip, 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hDepth : G.Q.V*G.Q.S ≤ b) (hOpp : ∀ tip, (G.E (!tip)).ρ < b)
    {M Xr L₀ η B K : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L₀ η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : ∀ tip, (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hb : 0 < b) (hEnds : χ (-b)=a ∧ χ b=a)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c)) :
    let P := F.P
    let Y := F.Y
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip right piece,
      j.1 = actualEndpointProfileParent tip right piece →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro P Y H i e j hLabel tip right piece hParent
  exact firstMode_refined_endpoint_ordinary_banks_on_square_band
    G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D (C tip) (hF tip) hOrder
    P i e (hZ tip) hρ hSmall (hdhi tip) (hRad tip) Lip hLip (hAxis tip) stop (hStop tip)
    hCollar (hEntrance tip) gL cMid gU lL rL u₀ u₁ N midData j right piece hParent marks hMarks h0
    (F.regular i) (F.inv i e) (fun y hy => by
      obtain ⟨_,_,_,hI₀,hS⟩ := F.fragment i e j hLabel
      exact ⟨(hI₀ y hy).2.2.1,(hS y hy).1⟩)
    hCutClosed (hContact j) (hDhi tip) hTiny (hTips tip) hDepth (hOpp tip)
    HS hTube (hA tip) hb hEnds hd hu hI

end
end Nuttall.DeficitII
