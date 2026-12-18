import Nuttall.DeficitIIFirstModeSquareUpperCircleBanksOfCalendar
import Nuttall.DeficitIIFirstModeActualNativeCircleTrimSide
import Nuttall.DeficitIIFirstModeUpperLeftCircleFlux
import Nuttall.DeficitIIFirstModeUpperRightCircleFlux

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterLog Airy Airy.Saddle
open scoped Topology Matrix BigOperators Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- Signed flux of a regular trimmed upper circle graph in the actual sorted square. -/
theorem firstMode_square_upper_circle_flux_of_calendar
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
    (circle : Bool → ℝ) (hCircle : ∀ t, circle t=1 ∨ circle t= -1) (k : Fin 2)
    (inv : ℝ → ℝ) {l r α β : ℝ}
    (hα : Y band.castSucc<α) (hαβ : α<β) (hβ : β<Y band.succ) (hlr : l<r)
    (hDeriv : ∀ e y, y∈Ioo (Y band.castSucc) (Y band.succ) →
      HasDerivAt (P.X band e) (P.X₁ band e y) y)
    (hOrd : ∀ y∈Ioo (Y band.castSucc) (Y band.succ), StrictMono (fun e => P.X band e y))
    (pole : ℂ) :
    let X := P.X band
    let Aall := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(Aall j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(Aall j).closedSource →
      v∈d8InternalAiryUnitAxis (D true) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E true).ρ →
      v.im∈marks) →
    let A := CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents G.E G.N G.R) j
    let orient := d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) j.1
    let reverse := decide (circle true=1)
    let mid := edge.castSucc.succ
    let W₀ := fun y => cartPoint (X mid y) y
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)
    let ell := upperVerticalGConstant a u h R lam ε
    let φ := fun z => phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let S := fun z => firstModeLensRow
      (endpointCircleLensRegion true (G.F true z))
      q p a b u h R lam d ε χ c ell z
    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)
    let Hout := fun z => WithLp.toLp 2
      (S z ᵥ* firstModeOuterModelInv a b d χ z)
    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp
    let F := fun j : Fin (P.m band+1) =>
      extendFrom (physicalHorizontalStripFace X α β j)
        (fun z => H z k)
    let Hminus := fun s =>
      if reverse then Hout (A.point s) else Hin (A.point s)
    let Δ := fun s => firstModeStoppedCircleJump
      G q a b u h R lam d ε χ
      true reverse (A.point s)-1

    Ioo l r⊆A.support →

    (StrictMonoOn (fun s => (A.point s).im) (Icc l r) ∨
     StrictAntiOn (fun s => (A.point s).im) (Icc l r)) →

    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →

    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →

    (∀ y∈Ioo (Y band.castSucc) (Y band.succ),
      inv y∈Ioo l r ∧ (A.point (inv y)).im=y ∧
      A.point (inv y)=W₀ y ∧
      (P.X₁ band) mid y=(A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
      (A.tangent (inv y)).im≠0) →

    ContinuousOn (P.X₁ band mid) (Icc α β) →
    (∀ y∈Icc α β, W₀ y≠pole) →
    cauchyArcCauchyScale 1 *
      (graphUpward
        (fun z => F edge.castSucc z/(z-pole))
        α β (X mid) ((P.X₁ band) mid) -
       graphUpward
        (fun z => F edge.succ z/(z-pole))
        α β (X edge.succ.castSucc) ((P.X₁ band) edge.succ.castSucc)) =
    ∫ s in s₀..s₁,
      cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) *
        (d8RowMul (Hminus s) (Δ s)).ofLp k := by
  intro X Aall carrier hContact hOld hAux A orient reverse mid W₀ s₀ s₁ ell φ PU S
    Hin Hout H F Hminus Δ hSupp hMon hJet hVC hInvGeo hX₁ hMiss
  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo (Y band.castSucc) (Y band.succ) :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hRows := actual_stopped_square_label_point_on_own_carrier G.E G.N G.R D
    G.Q.C₁ b χ Y T P bands bandOf hBand rows ord hLabels hCoords
  have hRow (t : ℝ) (ht : t∈Ioo (Y band.castSucc) (Y band.succ)) :
      W₀ t∈(Aall j).closedSource := by
    have hm := hRows band edge t ht
    rwa [hLabel] at hm
  have hReg (y : ℝ) (hy : y∈Icc α β) : y∉marks := by
    intro he
    have hMem : y∈Set.range Y := by rw [hCalendar]; exact Or.inr he
    obtain ⟨i,hi⟩ := hMem
    have hl := hSort.lt_iff_lt.mp ((hY y hy).1.trans_eq hi.symm)
    have hr := hSort.lt_iff_lt.mp (hi.trans_lt (hY y hy).2)
    change band.val < i.val at hl
    change i.val < band.val+1 at hr
    omega
  have hSide := firstMode_actual_native_circle_trim_side G.E G.N G.R j true slot hParent
    (X mid) hα hαβ.le hβ hRow (marks : Set ℝ) hReg hExt
    (fun y hy => (hDeriv mid y (hY y hy)).continuousAt.continuousWithinAt)
  have hBanks (y : ℝ) (hy : y∈Icc α β) :=
    firstMode_square_upper_circle_banks_of_calendar (h:=h) (R:=R) (lam:=lam) G D C hZ hChart hTip hOut hRad hq hd hρ
      hdhi hC hM HS c hI hu hρR hρS hSmall hClip hAxis hWidth hLower hUpper
      hOrder hSeparate hUC j slot hParent Y T P bands bandOf hBand rows ord hLabels hCoords
      band edge hLabel hSort marks hCalendar h0 hExt y (hY y hy)
      (hDeriv mid y (hY y hy)).continuousAt hContact hOld hAux
  have hLocal (y : ℝ) (hy : y∈Icc α β) : W₀ y∉curvedCut b χ ∧
      ContinuousAt S (W₀ y) ∧ ContinuousAt PU (W₀ y) ∧ IsUnit (PU (W₀ y)) := by
    refine ⟨?_, ?_⟩
    · intro he
      have ht := hOld (W₀ y) (hRow y (hY y hy)) he
      rw [show (W₀ y).im=y from cartPoint_im _ _] at ht
      exact hReg y hy ht
    exact firstMode_actual_native_upper_circle_germ_of_calendar (u:=u) (h:=h) (R:=R) (lam:=lam)
      (F:=G.F) G.Q G.E G.N G.R D C hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall
      hClip hAxis j slot hParent (X mid) (hY y hy) marks h0 (hReg y hy) hContact hOld hAux hRow
  rcases hSide with hL|hRgt
  · apply firstMode_upper_left_circle_band_flux (q:=q) (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) G c k HS j slot hParent (hRad true)
      circle hCircle X (P.X₁ band) (P.label band) edge hLabel inv
      hα hαβ hβ hlr hDeriv hOrd pole hSupp hMon hJet hVC hInvGeo hL hX₁ hMiss hLocal
    intro y hy
    have hh := hBanks y hy
    dsimp only at hh
    have he : ¬ ((G.E true).chart.tip.re < (cartPoint (P.X band edge.castSucc.succ y) y).re) := not_lt_of_gt (hL y hy)
    simpa only [if_neg he] using hh
  · apply firstMode_upper_right_circle_band_flux (q:=q) (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) G c k HS j slot hParent (hRad true)
      circle hCircle X (P.X₁ band) (P.label band) edge hLabel inv
      hα hαβ hβ hlr hDeriv hOrd pole hSupp hMon hJet hVC hInvGeo hRgt hX₁ hMiss hLocal
    intro y hy
    have hh := hBanks y hy
    dsimp only at hh
    have he : (G.E true).chart.tip.re < (cartPoint (P.X band edge.castSucc.succ y) y).re := hRgt y hy
    simpa only [if_pos he] using hh

end
end Nuttall.DeficitII
