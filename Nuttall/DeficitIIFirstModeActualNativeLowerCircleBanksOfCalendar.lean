import Nuttall.DeficitIIFirstModeActualNativeLowerCircleGermOfCalendar
import Nuttall.DeficitIIFirstModeCircleGermReflectionReverse
import Nuttall.DeficitIIFirstModeActualNativeCircleSide
import Nuttall.DeficitIIFirstModeLowerRightCircleBanks
import Nuttall.DeficitIIFirstModeLowerLeftCircleBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

/-- Exhaust both sides of the actual lower circle. The common row
germ and Airy unit come from the same native contact calendar. -/
theorem firstMode_actual_native_lower_circle_banks_of_calendar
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
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi)
    (marks : Set ℝ) (h0 : (0:ℝ)∈marks) (hReg : y∉marks)
    (hExt : (G.E false).chart.tip.im-(G.E false).ρ∈marks ∧
      (G.E false).chart.tip.im+(G.E false).ρ∈marks)
    (hX : ContinuousAt X y) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R)
    let carrier := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ
    let w := cartPoint (X y) y
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D false) (actualInternalAiryDirection (actualAuxAiryDirection k)) G.Q.C₁ (G.E false).ρ →
      v.im∈marks) →
    (∀ t∈Ioo lo hi, cartPoint (X t) t∈(A j).closedSource) →
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let ell := upperVerticalGConstant a u h R lam ε
    let PL := lowerParametrixReflection PU
    let S := fun z => firstModeLensRow (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z
    let Hin := WithLp.toLp 2 (S w ᵥ* (PL w)⁻¹)
    let Hout := WithLp.toLp 2 (S w ᵥ* firstModeOuterModelInv a b d χ w)
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp
    let right := (G.E false).chart.tip.re < w.re
    Tendsto H (𝓝[{z : ℂ | z.re<X z.im}] w) (𝓝 (if right then Hin.ofLp else Hout.ofLp)) ∧
    Tendsto H (𝓝[{z : ℂ | X z.im<z.re}] w) (𝓝 (if right then Hout.ofLp else Hin.ofLp)) ∧
    ∀ reverse : Bool,
      let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ false reverse w-1
      (if reverse then Hin else Hout) = d8RowMul (if reverse then Hout else Hin) (1+Δ) := by
  intro A carrier w hContact hOld hAux hRow φ PU ell PL S Hin Hout H right
  have hwY : w.im=y := cartPoint_im _ _
  have hwX : w.re=X y := cartPoint_re _ _
  have hY : w.im∈Ioo lo hi := by rwa [hwY]
  have hAt : w.re=X w.im := by rwa [hwY]
  have hx : ContinuousAt X w.im := by rwa [hwY]
  have hNe (t : ℝ) (ht : t∈marks) : w.im≠t := by
    intro he
    exact hReg ((hwY.symm.trans he).symm ▸ ht)
  have hc : G.Q.C₁*(G.E false).ρ≤G.Q.S := by rw [hRad]; exact hClip.le
  obtain ⟨hw,hs,hi,_,hb⟩ :=
    firstMode_actual_native_circle_regular_guards G.E G.N G.R D G.Q.C₁ a b χ marks
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hTip hOut h0 j false slot hParent hc (hAxis false)
      X hy hReg hContact hOld hAux hRow
  have hw' : ‖w-(G.E false).chart.tip‖=ε^8 := hw.trans (hRad false)
  have hb' : w∉d8InternalAirySectorInterfaces (D false) G.Q.C₁ (ε^8) := by
    simpa only [hRad false] using hb
  obtain ⟨_,hSlit,hPos,hNeg,hDom⟩ :=
    firstMode_circle_chart_and_log_guards G.Q (D false) (C false) (hChart false) hρ
      (hdhi false) (hC false) hM HS (hAxis false)
      (by linarith only [hρ,hρR])
      ((mul_le_mul_of_nonneg_left (show ε^8≤2*ε^8 by linarith only [hρ]) G.Q.U_pos.le).trans hρS)
      hw' hb'
  obtain ⟨_,hP,hUnit⟩ :=
    firstMode_actual_native_lower_circle_germ_of_calendar (u:=u) (h:=h) (R:=R) (lam:=lam)
      G.Q G.E G.N G.R D C hChart hTip hOut hRad hq hd hρ hdhi hC hM HS c hI hu hρR hρS hSmall
      hClip hAxis hEven hInv j slot hParent X hy marks h0 hReg hContact hOld hAux hRow
  obtain ⟨hPU,hPUUnit⟩ := firstMode_circle_reflected_parametrix_germ_reverse PU hP hUnit
  have hChartL : Chart G.Q (G.E false).chart.tip (G.F false) (F₁ false) (F₂ false)
      (G.E false).chart.Z (D false).Z₁ (-1) := by rw [hZ false]; exact C false
  have hRadius : ε^8<G.Q.R := by linarith only [hρ,hρR]
  rcases firstMode_actual_native_circle_horizontal_side G.E G.N G.R j false slot hParent X hy
    hRow marks hReg hExt with hl|hr
  · have hl' : w.re<(G.E false).chart.tip.re := hwX.trans_lt hl
    have hh := firstMode_lower_left_circle_ordinary_banks
      (u:=u) (h:=h) (R:=R) (lam:=lam) G c HS hd hu hI hChartL hρ hRad hRadius hWidth
      hLower hUpper hOrder hSeparate hUC hClip.le j slot hParent X hRow hY hx hAt hl'
      (hNe _ hExt.1) (hNe _ hExt.2) hs hi hDom hSlit hPos hNeg hPU hPUUnit
    simpa only [right,if_neg (not_lt_of_gt hl')] using hh
  · have hr' : (G.E false).chart.tip.re<w.re := hr.trans_eq hwX.symm
    have hh := firstMode_lower_right_circle_ordinary_banks
      (u:=u) (h:=h) (R:=R) (lam:=lam) G c HS hd hu hI hChartL hρ hRad hRadius hWidth
      hLower hUpper hOrder hSeparate hUC hClip.le j slot hParent X hRow hY hx hAt hr'
      (hNe _ hExt.1) (hNe _ hExt.2) hs hi hDom hSlit hPos hNeg hPU hPUUnit
    simpa only [right,if_pos hr'] using hh

end
end Nuttall.DeficitII
