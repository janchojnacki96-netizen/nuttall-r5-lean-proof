import Nuttall.DeficitIIFirstModeSquareCircleOrdinaryCallbacks
import Nuttall.DeficitIIFirstModePhysicalSquareFrame

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- Ordinary physical circle limits on every regular height of the
same square edge, with continuity from that edge's exact jet. -/
theorem firstMode_physical_square_frame_circle_ordinary
    {q p : ℕ} {a b u h R lam d ε Xr L η B Bcap M : ℝ} {χ : ℝ→ℝ} {W : Set ℂ}
    (G : D10ActualStoppedContour)
    {Lc F₁ F₂ : Bool→ℂ→ℂ} {dl dh : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip (Lc t) G.Q.R G.Q.S (dl t) (dh t) G.Q.K)
    (C : ∀ t, Chart G.Q (G.E t).chart.tip (G.F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (if t then 1 else -1))
    (hZ : ∀ t, (G.E t).chart.Z=(D t).Z)
    (hChart : ∀ t, G.F t = fun z => Lc t (z-(G.E t).chart.tip))
    (hTip : ∀ t : Bool, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (G.E t).o=if t then I else -I)
    (hRad : ∀ t, (G.E t).ρ=ε^8)
    (hq : 0<q) (hd : 0<d) (hρ : 0<ε^8)
    (hdhi : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁) (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B Bcap χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hu : 0<u) (hρR : 2*ε^8≤G.Q.R) (hρS : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hClip : G.Q.C₁*ε^8 < G.Q.S)
    (hAxis : ∀ tip t, t∈Icc 0 G.Q.S → (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower : (G.E false).chart.tip.im≤((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤(G.E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : ∀ tip, 2*ε^8<‖(G.E tip).chart.tip-(G.E (!tip)).chart.tip‖)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hUC : G.Q.U<G.Q.C₁)
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame G D G.Q.C₁ b χ marks pole T)
    (h0 : (0:ℝ)∈marks)
    (hExt : ∀ tip, (G.E tip).chart.tip.im-(G.E tip).ρ∈marks ∧
      (G.E tip).chart.tip.im+(G.E tip).ρ∈marks) :
    let P := F.P
    let Y := F.Y
    let A := d10StoppedSource G.E G.N G.R
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ j v, v∈(A j).closedSource → v∈curvedCut b χ → v.im∈marks) →
    (∀ j (tip : Bool) (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E tip).ρ →
      v.im∈marks) →
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ tip slot,
      j.1 = Sum.inl (tip,Sum.inl slot) →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro P Y A carrier hContact hOld hAux ell H i e j hLabel tip slot hParent
  cases tip
  · exact firstMode_square_lower_circle_ordinary_callback (h:=h) (R:=R) (lam:=lam)
      G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall hClip
      hAxis hEven hInv hWidth hLower hUpper hOrder (hSeparate false) hUC j slot hParent
      Y T P _ F.band F.band_eq F.rows F.ord F.label_eq (fun i e t => (F.coord_eq i e t).1)
      i e hLabel F.sorted marks F.range_eq h0 (hExt false) hContact (hOld j) (hAux j false)
  · exact firstMode_square_upper_circle_ordinary_callback (h:=h) (R:=R) (lam:=lam)
      G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall hClip
      hAxis hWidth hLower hUpper hOrder (hSeparate true) hUC j slot hParent
      Y T P _ F.band F.band_eq F.rows F.ord F.label_eq (fun i e t => (F.coord_eq i e t).1)
      i e hLabel F.sorted marks F.range_eq h0 (hExt true) hContact (hOld j) (hAux j true)

end
end Nuttall.DeficitII
