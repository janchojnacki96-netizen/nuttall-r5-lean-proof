import Nuttall.DeficitIIFirstModeUpperRightCircleNativeTrace
import Nuttall.DeficitIIFirstModeUpperLeftCircleNativeTrace
import Nuttall.DeficitIIFirstModeUpperCircleActualCommonGerms

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI PhysicalCutClearance TruncatedDeformation LowerEndpointGraph CurvedRoot LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open scoped Topology Matrix BigOperators
noncomputable section

set_option maxHeartbeats 4600000 in
/-- Both upper half circles give the exact native probed trace and jump
from the physical chart. The two ordinary continuity premises and unit
are supplied by the actual first-mode germ, not required as receipts. -/
theorem firstMode_upper_circle_literal_trace_from_actual_germs
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K M dlo dhi : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    {Lc F₁ F₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hInverse : (G.E true).chart.Z = D.Z)
    (hChart : G.F true = fun z => Lc (z-cartPoint a b))
    (hq : 0<q) (hd : 0<d) (hu : 0<u) (hdhi : 0<dhi) (hC : 2*dhi≤G.Q.C₁) (hM : 1<M)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ₂R : 2*ε^8≤G.Q.R) (hρ₂S : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 G.Q.S, D.Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (true,.inl arc))).count)
    (X : ℝ → ℝ)
    {lo hi : ℝ}
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          (⟨Sum.inl (true,.inl arc),child⟩ : D8StoppedArcIndex G.E G.N G.R)).closedSource)
    {w : ℂ}
    (hwY : w.im∈Ioo lo hi)
    (hX : ContinuousAt X w.im)
    (hAt : w.re=X w.im)
    (hTrans : w.re≠(G.E true).chart.tip.re)
    (hLo : w.im≠
      (G.E true).chart.tip.im-(G.E true).ρ)
    (hHi : w.im≠
      (G.E true).chart.tip.im+(G.E true).ρ)
    (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (hBad : w∉d8InternalAirySectorInterfaces D G.Q.C₁ (ε^8))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle true=1 ∨ circle true= -1) (s : ℝ)
    (hs : s∈(G.E true).support (.inl arc))
    (hPt : (G.E true).point (.inl arc) s=w) :
    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (true,.inl arc),child⟩
    let Hp := if circle true=1 then Hin w else Hout w
    let Hm := if circle true=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ true (decide (circle true=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
  intro ell φ PU S Hin Hout H i Hp Hm Δ
  have C' : Chart G.Q (G.E true).chart.tip (G.F true) F₁ F₂
      (G.E true).chart.Z D.Z₁ 1 := by rw [hTip,hInverse]; exact C
  have hSphere := actual_stopped_atlas_native_circle_row_sphere G.E G.N G.R i true arc rfl X hRow
  have hCart : cartPoint (X w.im) w.im = w := by
    apply Complex.ext
    · rw [cartPoint_re,←hAt]
    · exact cartPoint_im _ _
  have hw := hSphere w.im hwY
  rw [hCart,hTip,hRad true] at hw
  have hCut : w∉curvedCut b χ := by
    intro ht
    apply hSrc
    rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl ht
  have hG := firstMode_upper_circle_commonRow_and_parametrix_from_actual_guards
    (u:=u) (h:=h) (R:=R) (lam:=lam) G.Q D C hChart hq hd hρ hdhi hC hM HS c hI
    hw hBad hu hSrc hIm hρ₂R hρ₂S hSmall hAxis
  rcases lt_or_gt_of_ne hTrans with hSide|hSide
  · exact firstMode_upper_left_circle_literal_native_trace G c HS C' hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate hUC hClip arc child X hRow hwY hX hAt hSide
      hLo hHi hCut circle kind hc s hs hPt hG.1 hG.2.1 hG.2.2
  · exact firstMode_upper_right_circle_literal_native_trace G c HS C' hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate hUC hClip arc child X hRow hwY hX hAt hSide
      hLo hHi hCut circle kind hc s hs hPt hG.1 hG.2.1 hG.2.2

end
end Nuttall.DeficitII
