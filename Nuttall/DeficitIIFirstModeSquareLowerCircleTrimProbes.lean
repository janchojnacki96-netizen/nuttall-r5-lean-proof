import Nuttall.DeficitIIFirstModeSquareLowerCircleProbesOfCalendar
import Nuttall.DeficitIIFirstModeTrimInverseGraphRoundtrip
import Nuttall.DeficitIIFirstModeSquareLowerCircleBanksOfCalendar
import Nuttall.DeficitIIFirstModeCircleOrdinaryToNativeProbe
import Nuttall.DeficitIIFirstModeActualNativeLowerCircleBanksOfCalendar
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- Every parameter of the same physical lower circle trim has the exact oriented bank probes and jump. -/
theorem firstMode_square_lower_circle_trim_probes_and_jump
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
    (slot : Fin 24) (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (false,.inl slot))).count)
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
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (h0 : (0:ℝ)∈marks)
    (hExt : (G.E false).chart.tip.im-(G.E false).ρ∈marks ∧
      (G.E false).chart.tip.im+(G.E false).ρ∈marks)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (hCircle : circle false=1 ∨ circle false= -1) 
    (inv : ℝ→ℝ) {l r α β : ℝ}
    (hα : Y band.castSucc<α) (hαβ : α≤β) (hβ : β<Y band.succ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (false,.inl slot),child⟩
    let X := P.X band edge.castSucc.succ
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    P.label band edge = Sum.inl j →
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D false) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E false).ρ →
      v.im∈marks) →
    (StrictMonoOn (fun s => ((A j).point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => ((A j).point s).im) (Icc l r)) →
    (∀ t∈Ioo (Y band.castSucc) (Y band.succ),
      inv t∈Ioo l r ∧ ((A j).point (inv t)).im=t ∧
      (A j).point (inv t)=cartPoint (X t) t ∧ inv t∈(A j).support) →
    ∀ s∈uIcc (inv α) (inv β),
    let w := (A j).point s
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let ell := upperVerticalGConstant a u h R lam ε
    let PL := lowerParametrixReflection PU
    let S := fun z => firstModeLensRow (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z
    let Hin := WithLp.toLp 2 (S w ᵥ* (PL w)⁻¹)
    let Hout := WithLp.toLp 2 (S w ᵥ* firstModeOuterModelInv a b d χ w)
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp
    let rev := decide (circle false=1)
    let Hp := if rev then Hin else Hout
    let Hm := if rev then Hout else Hin
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ false rev w-1
    Hp=d8RowMul Hm (1+Δ) ∧
    ∀ k : Fin 2,
      Tendsto (fun v => H (d10StoppedProbe circle kind 1 v j s) k) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp k)) ∧
      Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v j s) k) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp k)) := by
  intro j X A carrier hLabel hContact hOld hAux hMon hInv₀ s hs w φ PU ell PL S Hin Hout H rev Hp Hm Δ
  let y := w.im
  obtain ⟨hy,_,hPoint,hSup⟩ := native_trim_inverse_roundtrip_on_sorted_graph (A j).point X inv (A j).support
    hα hαβ hβ hMon hInv₀ s hs
  have hy' : y∈Ioo (Y band.castSucc) (Y band.succ) :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hX : ContinuousAt X y := (P.jets band edge.castSucc.succ y hy').1.continuousAt
  have hS : s∈(G.E false).support (.inl slot) :=
    (G.E false).analyticSource_support _ ▸ hSup
  have hx : (G.E false).point (.inl slot) s=cartPoint (X y) y :=
    ((G.E false).analyticSource_point (.inl slot) hS).symm.trans hPoint
  have hAll (k : Fin 2) := firstMode_square_lower_circle_probes_and_jump_of_calendar
    (h:=h) (R:=R) (lam:=lam) G D C hZ hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall
    hClip hAxis hEven hInv hWidth hLower hUpper hOrder hSeparate hUC slot child
    Y T P bands bandOf hBand rows ord hLabels hCoords band edge hSort marks hCalendar h0 hExt
    y hy' hX s hS circle kind hCircle k hLabel hx hContact hOld hAux
  refine ⟨?_,?_⟩
  · have hh := (hAll 0).2.2
    simpa only [X,w,y,←hPoint] using hh
  · intro k
    have hh := hAll k
    exact ⟨by simpa only [X,w,y,←hPoint] using hh.1,
      by simpa only [X,w,y,←hPoint] using hh.2.1⟩

end
end Nuttall.DeficitII
