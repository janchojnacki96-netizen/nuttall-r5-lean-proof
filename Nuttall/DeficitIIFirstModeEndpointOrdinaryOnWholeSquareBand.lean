import Nuttall.DeficitIIFirstModeEndpointOrdinaryViaSquareInverse

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot TruncatedDeformation
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Supply the endpoint branch of the native ordinary-band condition on the complete open height interval, using the same assigned inverse throughout. -/
theorem firstMode_refined_endpoint_ordinary_banks_on_square_band
    (G : D10ActualStoppedContour)
    (F₁ F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z=L tip (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    {nBand : ℕ} {Y : Fin (nBand+2) → ℝ} {T : ℝ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z))
    (band : Fin (nBand+1)) (edge : Fin (P.m band))
    (hZ : (D tip).Z = (G.E tip).chart.Z)
    (hρ : ρ ∈ Ioc 0 G.Q.ρmax) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : 0 < dhi tip)
    (hRad : (G.E tip).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier G.E false bank ∪ d8StoppedCollarCarrier G.E true bank) ∪
        ⋃ j, (G.N bank j).closedSource))
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, (G.E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ right, let s := stop tip right
      2*(G.Q.C₁*ρ) ≤ s ∧ s ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam G.E G.Q tip)
    (hCollar : ∀ t right, ((G.E t).collar (endpointLensUpper t right)).stop = G.Q.C₁*ρ)
    (hEntrance : ∀ right, let s := ((G.E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ G.Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(G.E tip).chart.tip‖ = ρ)
    (gL cMid gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (cMid right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (midData : ∀ right, D8LipMiddleData (gL right) (cMid right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    (j : D8StoppedArcIndex G.E G.N G.R) (right : Bool) (piece : Option Bool)
    (hParent : j.1 = actualEndpointProfileParent tip right piece)
    (marks : Set ℝ)
    (hMarks : actualEndpointProfileEndpointHeights G.E G.Q.C₁ ρ G.Q.c₁ stop ⊆ marks)
    (h0 : (0:ℝ) ∈ marks)
    (hRegular : ∀ y ∈ Ioo (Y band.castSucc) (Y band.succ), y ∉ marks)
    (inv : ℝ → ℝ)
    (hInv : ∀ y ∈ Ioo (Y band.castSucc) (Y band.succ),
      (d10StoppedSource G.E G.N G.R j).point (inv y) =
        cartPoint (P.X band edge.castSucc.succ y) y ∧
      inv y ∈ (d10StoppedSource G.E G.N G.R j).support)
    (hCutClosed : IsClosed (curvedCut b χ))
    (hContact : ∀ z ∈ (d10StoppedSource G.E G.N G.R j).closedSource,
      z ∈ curvedCut b χ → z.im ∈ marks)
    (hDhi : 2*dhi tip ≤ G.Q.C₁)
    (hTiny : G.Q.V*(2*(G.Q.C₁*ρ)) < G.Q.my*G.Q.t₀)
    (hTips : 2*b ≤ ‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hDepth : G.Q.V*G.Q.S ≤ b) (hOpp : (G.E (!tip)).ρ < b)
    {M Xr L₀ η B K : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L₀ η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hb : 0 < b) (hEnds : χ (-b)=a ∧ χ b=a)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c)) :
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    ∀ y ∈ Ioo (Y band.castSucc) (Y band.succ),
    let w := cartPoint (P.X band edge.castSucc.succ y) y
    ∀ k : Fin 2, ∃ west east : ℂ,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < P.X band edge.castSucc.succ z.im}] w) (𝓝 west) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | P.X band edge.castSucc.succ z.im < z.re}] w) (𝓝 east) := by
  intro H y hy
  obtain ⟨hP,hS⟩ := hInv y hy
  exact firstMode_refined_endpoint_ordinary_banks_of_square_inverse
    G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder
    P band edge hy hZ hρ hSmall hdhi hRad Lip hLip hAxis stop hStop hCollar hEntrance
    gL cMid gU lL rL u₀ u₁ N midData j right piece hParent marks hMarks h0
    (hRegular y hy) inv hP hS hCutClosed hContact hDhi hTiny hTips hDepth hOpp
    HS hTube hA hb hEnds hd hu hI

end
end Nuttall.DeficitII
