import Nuttall.DeficitIIFirstModeEndpointOrdinaryOnExactSquare
import Nuttall.DeficitIIFirstModeEndpointModelImageAnalyticGuards
import Nuttall.DeficitIActualRefinedEndpointProfileRegularAdmission

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot TruncatedDeformation
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- For a regular edge of the actual endpoint atlas, recover both ordinary banks from the same marked source and the actual transverse model tube. -/
theorem firstMode_refined_endpoint_ordinary_banks_of_same_square_calendar
    (G : D10ActualStoppedContour)
    (F₁ F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z=L tip (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    {nBand : ℕ} {Y : Fin (nBand+2) → ℝ} {T y : ℝ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z))
    (band : Fin (nBand+1)) (edge : Fin (P.m band))
    (hy : y ∈ Ioo (Y band.castSucc) (Y band.succ))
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
    (h0 : (0:ℝ) ∈ marks) (hRegular : y ∉ marks)
    (hAt : cartPoint (P.X band edge.castSucc.succ y) y ∈ (d10StoppedSource G.E G.N G.R j).closedSource)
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
    {rExit rEnd : ℝ} (hExit₀ : 0 < rExit) (hExit : rExit ≤ G.Q.C₁*ρ)
    (hEnd₀ : 2*(G.Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ G.Q.S)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (sideSign tip*b))
    (hb : 0 < b) (hEnds : χ (-b)=a ∧ χ b=a)
    (hModel : cartPoint (P.X band edge.castSucc.succ y) y ∈
      (D tip).Z '' LensActualEndpointSupport.modelSupport ρ G.Q.c₁ G.Q.C₁ rExit rEnd (endpointLensUpper tip right))
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c)) :
    let w := cartPoint (P.X band edge.castSucc.succ y) y
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    ∀ k : Fin 2, ∃ west east : ℂ,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < P.X band edge.castSucc.succ z.im}] w) (𝓝 west) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | P.X band edge.castSucc.succ z.im < z.re}] w) (𝓝 east) := by
  intro w H
  have hwY : w.im = y := cartPoint_im _ _
  have hwReg : w.im ∉ marks := by rw [hwY]; exact hRegular
  have hwCut : w ∉ curvedCut b χ := fun hc => hwReg (hContact w hAt hc)
  have hwOff : ∀ᶠ z in 𝓝 w, z ∉ curvedCut b χ := hCutClosed.isOpen_compl.mem_nhds hwCut
  have hwIm : w.im ≠ 0 := fun h => hwReg (h.symm ▸ h0)
  obtain ⟨hl,hw,hc,he,hDis,hSel⟩ :=
    actual_refined_endpoint_profile_regular_admission G.E G.Q G.N G.R tip right (D tip) C hF
      hZ.symm hRad hdhi hDhi hSmall hTiny hTips hDepth hOpp stop
      ((hStop right).1.trans (hStop right).2.1) (hStop right).2.1 (hStop right).1
      (hStop right).2.2 (N right) (hCollar tip right) piece marks hMarks j hParent hwReg hAt
  have hAxis' : ∀ t ∈ Icc 0 G.Q.S, (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ := by
    intro t ht
    rw [hZ]
    exact hAxis t ht
  obtain ⟨hSrc,hDom⟩ := firstMode_endpoint_model_image_analytic_guards (D tip) C HS hAxis'
    (endpointLensUpper tip right) hρ.1 hSmall hExit₀ hExit hEnd₀ hDisk hTube hA hb hDepth hEnds hModel hwCut
  exact firstMode_endpoint_ordinary_banks_on_square_from_log_domain
    G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder
    (l := G.F tip w) hl (by simpa only [hw] using hSel) (by simpa only [hw] using hDis)
    P band edge hy hw hZ hρ hSmall hdhi hRad Lip hLip hAxis stop hStop hCollar hEntrance
    gL cMid gU lL rL u₀ u₁ N midData
    (by simpa only [hw] using hc) (by simpa only [hw] using he) (by simpa only [hw] using hwOff)
    HS (by simpa only [hw] using hDom) (by simpa only [hw] using hSrc)
    (by simpa only [hw] using hwIm) hd hu hI

end
end Nuttall.DeficitII
