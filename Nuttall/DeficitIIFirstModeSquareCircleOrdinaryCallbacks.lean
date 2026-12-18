import Nuttall.DeficitIIFirstModeSquareUpperCircleBanksOfCalendar
import Nuttall.DeficitIIFirstModeSquareLowerCircleBanksOfCalendar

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
theorem firstMode_square_upper_circle_ordinary_callback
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
    (hSeparate : 2*ε^8<‖(G.E true).chart.tip-(G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (j : D8StoppedArcIndex G.E G.N G.R) (slot : Fin 24)
    (hParent : j.1=Sum.inl (true,Sum.inl slot))
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl j)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (h0 : (0:ℝ)∈marks)
    (hExt : (G.E true).chart.tip.im-(G.E true).ρ∈marks ∧
      (G.E true).chart.tip.im+(G.E true).ρ∈marks)
    :
    let X := P.X band edge.castSucc.succ
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D true) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E true).ρ →
      v.im∈marks) →
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    ∀ y ∈ Ioo (Y band.castSucc) (Y band.succ), ∀ k : Fin 2, ∃ west east : ℂ,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < X z.im}] (cartPoint (X y) y)) (𝓝 west) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | X z.im < z.re}] (cartPoint (X y) y)) (𝓝 east) := by
  intro X A carrier hContact hOld hAux ell H y hy k
  have hc : ContinuousAt (P.X band edge.castSucc.succ) y :=
    (P.jets band edge.castSucc.succ y hy).1.continuousAt
  have hh := firstMode_square_upper_circle_banks_of_calendar (h:=h) (R:=R) (lam:=lam)
    G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall hClip
    hAxis hWidth hLower hUpper hOrder hSeparate hUC j slot hParent Y T P bands bandOf
    hBand rows ord hLabels hCoords band edge hLabel hSort marks hCalendar h0 hExt
    y hy hc hContact hOld hAux
  exact ⟨_,_,(tendsto_pi_nhds.mp hh.1) k,(tendsto_pi_nhds.mp hh.2.1) k⟩

/-- Ordinary physical circle limits on every regular height of the
same square edge, with continuity from that edge's exact jet. -/
theorem firstMode_square_lower_circle_ordinary_callback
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
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower : (G.E false).chart.tip.im≤((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤(G.E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<‖(G.E false).chart.tip-(G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (j : D8StoppedArcIndex G.E G.N G.R) (slot : Fin 24)
    (hParent : j.1=Sum.inl (false,Sum.inl slot))
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl j)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (h0 : (0:ℝ)∈marks)
    (hExt : (G.E false).chart.tip.im-(G.E false).ρ∈marks ∧
      (G.E false).chart.tip.im+(G.E false).ρ∈marks)
    :
    let X := P.X band edge.castSucc.succ
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D false) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E false).ρ →
      v.im∈marks) →
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell
    ∀ y ∈ Ioo (Y band.castSucc) (Y band.succ), ∀ k : Fin 2, ∃ west east : ℂ,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < X z.im}] (cartPoint (X y) y)) (𝓝 west) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | X z.im < z.re}] (cartPoint (X y) y)) (𝓝 east) := by
  intro X A carrier hContact hOld hAux ell H y hy k
  have hc : ContinuousAt (P.X band edge.castSucc.succ) y :=
    (P.jets band edge.castSucc.succ y hy).1.continuousAt
  have hh := firstMode_square_lower_circle_banks_of_calendar (h:=h) (R:=R) (lam:=lam)
    G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall hClip
    hAxis hEven hInv hWidth hLower hUpper hOrder hSeparate hUC j slot hParent Y T P bands bandOf
    hBand rows ord hLabels hCoords band edge hLabel hSort marks hCalendar h0 hExt
    y hy hc hContact hOld hAux
  exact ⟨_,_,(tendsto_pi_nhds.mp hh.1) k,(tendsto_pi_nhds.mp hh.2.1) k⟩

end
end Nuttall.DeficitII
