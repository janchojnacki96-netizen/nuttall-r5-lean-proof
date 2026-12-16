import Nuttall.DeficitIIFirstModeLowerLeftCircleBanks
import Nuttall.DeficitIIFirstModeCircleRadialBanksFromSorted
import Nuttall.DeficitIIFirstModeNativeCircleD9Probes

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI TruncatedDeformation LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section

set_option maxHeartbeats 4500000 in
/-- The already verified lower-left physical graph banks give both
exact D9 normal limits and the original circle jump, on that same row. -/
theorem firstMode_lower_left_circle_literal_native_trace
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E false).chart.tip
      (G.F false) F₁ F₂
      (G.E false).chart.Z Z₁ (-1))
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
      ‖(G.E false).chart.tip-(G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (false,.inl arc))).count)
    (X : ℝ → ℝ)
    {lo hi : ℝ}
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          (⟨Sum.inl (false,.inl arc),child⟩ : D8StoppedArcIndex G.E G.N G.R)).closedSource)
    {w : ℂ}
    (hwY : w.im∈Ioo lo hi)
    (hX : ContinuousAt X w.im)
    (hAt : w.re=X w.im)
    (hLeft : w.re<(G.E false).chart.tip.re)
    (hLo : w.im≠
      (G.E false).chart.tip.im-(G.E false).ρ)
    (hHi : w.im≠
      (G.E false).chart.tip.im+(G.E false).ρ)
    (hSrc : w∉range (physicalMomentPoint a b χ))
    (hIm : w.im≠0)
    (hDom : w∈firstModeLogDomain d)
    (hSlit : G.F false w∈slitPlane)
    (hPos : (G.F false w).arg≠2*Real.pi/3)
    (hNeg : (G.F false w).arg≠ -(2*Real.pi/3))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle false=1 ∨ circle false= -1) (s : ℝ)
    (hs : s∈(G.E false).support (.inl arc))
    (hPt : (G.E false).point (.inl arc) s=w) :
    let ell := upperVerticalGConstant a u h R lam ε
    let φ := fun z => phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let PL := lowerParametrixReflection PU
    let S := fun z => firstModeLensRow
      (endpointCircleLensRegion false (G.F false z))
      q p a b u h R lam d ε χ c ell z
    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)
    let Hout := fun z => WithLp.toLp 2
      (S z ᵥ* firstModeOuterModelInv a b d χ z)
    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    ContinuousAt PU (conj w) →
    IsUnit (PU (conj w)) →

    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (false,.inl arc),child⟩
    let Hp := if circle false=1 then Hin w else Hout w
    let Hm := if circle false=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ false (decide (circle false=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
  intro ell φ PU PL S Hin Hout H hPU hUnit i Hp Hm Δ
  have hB := firstMode_lower_left_circle_ordinary_banks G c HS hd hu hI C hρ hRad hρR hWidth
    hLower hUpper hOrder hSeparate hUC hClip i arc rfl X hRow hwY hX hAt hLeft hLo hHi hSrc hIm hDom hSlit hPos hNeg hPU hUnit
  have hSphere := actual_stopped_atlas_native_circle_row_sphere G.E G.N G.R i false arc rfl X hRow
  have hCart : cartPoint (X w.im) w.im = w := by
    apply Complex.ext
    · rw [cartPoint_re,←hAt]
    · exact cartPoint_im _ _
  have hw := hSphere w.im hwY
  rw [hCart] at hw
  have hInterval : ∀ᶠ y : ℝ in 𝓝 w.im, y∈Ioo lo hi := Ioo_mem_nhds hwY.1 hwY.2
  have hNear : ∀ᶠ y : ℝ in 𝓝 w.im,
      ‖cartPoint (X y) y-(G.E false).chart.tip‖=(G.E false).ρ :=
    hInterval.mono (fun y hy => hSphere y hy)
  have hNotRight : ¬ (G.E false).chart.tip.re<w.re := not_lt_of_gt hLeft
  have hSide := firstMode_circle_radial_banks_of_sorted G.E false X hX hAt H
    (Hin w).ofLp (Hout w).ofLp hw hLo hHi hNear
    (by simpa only [if_neg hNotRight] using hB.1)
    (by simpa only [if_neg hNotRight] using hB.2.1)
  have hN := firstMode_circle_d9_probes_of_whole_side_limits circle kind false arc child s H
    (Hin w).ofLp (Hout w).ofLp hc hs
    (by rw [hPt]; exact hSide.1) (by rw [hPt]; exact hSide.2)
  have hMinusOne : (-1:ℝ) ≠ 1 := by norm_num
  rcases hc with hsign|hsign
  · exact ⟨by simpa [Hp,hsign,hMinusOne] using hN 1 (Or.inl rfl),
      by simpa [Hm,hsign,hMinusOne] using hN (-1) (Or.inr rfl),
      by simpa [Hp,Hm,Δ,hsign,hMinusOne] using hB.2.2 true⟩
  · exact ⟨by simpa [Hp,hsign,hMinusOne] using hN 1 (Or.inl rfl),
      by simpa [Hm,hsign,hMinusOne] using hN (-1) (Or.inr rfl),
      by simpa [Hp,Hm,Δ,hsign,hMinusOne] using hB.2.2 false⟩

end
end Nuttall.DeficitII
