import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP
import Nuttall.DeficitIActualStoppedNativeEndpointProfileSortedBanksOfPhysicalData
import Nuttall.DeficitIActualStoppedHNativeRaySortedOrdinaryBanksOfPhysicalData
import Nuttall.DeficitIActualStoppedNativeMiddleSortedOrdinaryBanksOfPhysicalData
import Nuttall.DeficitIActualStoppedHNativeCircleSortedOrdinaryBanksOfD7

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
/-- Every actual native family supplies the ordinary strict-side
limits of the same stopped row on the same P. The inputs for the
circle are the genuine D7 point T and selected scalar/matrix
continuities, not a normal or ordinary bank statement. -/
theorem actual_stopped_square_native_ordinary_banks_of_physical_families
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ b : ℝ} {χ : ℝ → ℝ}
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {L : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ} (F₁ F₂ : Bool → ℂ → ℂ)
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, F tip z = L tip (z-(E tip).chart.tip))
    (hZ : ∀ t, (D t).Z = (E t).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : ∀ tip, 0 < dhi tip)
    (hAxis : ∀ tip, ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ tip right, let s := stop tip right
      2*(Q.C₁*ρ) ≤ s ∧ s ≤ Q.S ∧
      ((D tip).Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam E Q tip)
    (hCollar : ∀ t right, ((E t).collar (endpointLensUpper t right)).stop = Q.C₁*ρ)
    (hρE : ∀ t, (E t).ρ=ρ)
    (gL c gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (c right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    {q p : ℕ} (hq : 0 < q) (coef : Fin p→ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a u h R₀ lam dTube δ Kmax MTube Xr Ls η Bcap Gcap : ℝ}
    (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ MTube 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η Bcap Gcap χ (deriv χ) (weightLog dTube) U V W)
    (htModel : ∀ t j, ∀ z∈modelSupport ρ Q.c₁ Q.C₁
      ((E t).collar (endpointLensUpper t j)).start (stop t j) (endpointLensUpper t j),
      (E t).chart.Z z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (htMiddle : ∀ j, ∀ z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (c j) (gU j)) '' Icc (lL j) (u₁ j),
      z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hDeriv : ∀ t∈Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDhi : ∀ tip, 2*dhi tip≤Q.C₁)
    (hTips : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀) (hTurn : 2*(Q.C₁*ρ)≤Q.S)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidthR : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hρR : ρ<Q.R) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hUC : Q.U<Q.C₁) (hCutρ : Q.C₁*ρ≤Q.S)
    (hEta : η=δ/2) (hBcap : Bcap=physicalSzegoDerivativeCap δ)
    (hGcap : Gcap=physicalSzegoValueCap δ Kmax)
    (hU : U=physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hV : V=physicalWeightLogDomain dTube) (hW : W=physicalSzegoGuard a)
    (hMiddleGraph : ∀ right, d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (c right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right)
    (hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam E Q false ∧
      u₁ right=d8ActualStoppedLensSeam E Q true)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (frame : ℝ)
    (P : D8StoppedSquareBandCoordinates E M R Y frame
      (⋃ j, d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (band : Fin (n+1)≃bands)
    (hBand : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ a : D8AugmentedHeightParent E M R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ a) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i)≃Sigma (fun a : D8AugmentedHeightParent E M R =>
      Fin (rows (band i) a).count))
    (hLabel : ∀ i e, P.label i e=(ord i e).1)
    (hRow : ∀ i e t, P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t)
    (hGap : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y))
    (hEndpointMarks : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ Set.range Y)
    (hCircleMarks : ∀ tip, (E tip).chart.tip.im-ρ∈Set.range Y ∧
      (E tip).chart.tip.im+ρ∈Set.range Y)
    (hRayMarks : ∀ tip, ((E tip).outRay 0).im∈Set.range Y)
    (hSeamMarks : ∀ tip, d8ActualStoppedLensSeam E Q tip∈Set.range Y)
    (hOrig : ∀ i e j, P.label i e=Sum.inl j →
      (∀ tip, j.1≠Sum.inl (tip,Sum.inr none)) → ∀ y∈Ioo (Y i.castSucc) (Y i.succ),
      cartPoint (P.X i e.castSucc.succ y) y ∉ range (physicalMomentPoint a b χ))
    (hMiddleRegular : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∉Set.range Y →
      let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y<χ y ∧ χ y<g true y ∧
      (∀ right tip, (E tip).ρ<‖cartPoint (g right y) y-(E tip).chart.tip‖))
    {κ c₀ Kbudget Wbudget Mbudget : ℝ} :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let φ := fun w : ℂ => phaseWithRoot a u h R₀ lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    dTube=d → 128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    D7CircleBudget (q:ℝ) ρ κ ε c₀ Kbudget Wbudget Mbudget →
    (∀ tip (v : ℂ), ‖v-(E tip).chart.tip‖=ρ →
      v.im∉Set.range Y → v∉range (physicalMomentPoint a b χ) →
      let w := if tip then v else conj v
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        q p a b u h R₀ lam d ε χ coef ell z
      ∃ T : D7CircleTrace (q:ℝ) ρ κ ε c₀ Kbudget Wbudget Mbudget,
        d7CircleUpper T=PU w ∧ T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) ∧
        ContinuousAt PU w ∧ ContinuousAt S v) →
    ∀ i e j, P.label i e=Sum.inl j → ∀ y∈Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ vW vE : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 vW) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 vE) := by
  intro ε d φ PU H hd hClear hDensity B hD7 i e j hj y hy k
  let x := P.X i e.castSucc.succ
  let w := cartPoint (x y) y
  have hRowN (t : ℝ) (ht : t∈Ioo (Y i.castSucc) (Y i.succ)) :
      cartPoint (x t) t ∈ (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource := by
    have hs := actual_stopped_square_label_point_on_own_carrier E M R D Q.C₁ b χ Y frame P
      bands band hBand rows ord hLabel hRow i e t ht
    rw [hj] at hs
    exact hs
  have hCal : w.im∉Set.range Y := by
    have h := Set.disjoint_left.mp (hGap i) hy
    simpa only [w,cartPoint_im] using h
  have hY : w.im∈Ioo (Y i.castSucc) (Y i.succ) := by simpa only [w,cartPoint_im] using hy
  have hXw : w.re=x w.im := by simp only [w,cartPoint_re,cartPoint_im]
  have CT (tip : Bool) : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (D tip).Z₁ (sideSign tip) := by
    rw [←hZ tip]
    exact C tip
  have HTO : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) := hd ▸ HT
  have HSO : SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
    rw [←hEta,←hBcap,←hGcap,←hd,←hU,←hV,←hW]
    exact HS
  have hCutOf (hjOff : w∉range (physicalMomentPoint a b χ)) : w∉curvedCut b χ := by
    intro hw
    apply hjOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hw
  have sep (tip : Bool) : 2*ρ<‖(E tip).chart.tip-(E (!tip)).chart.tip‖ :=
    (mul_lt_mul_of_pos_left hρb (by norm_num : (0:ℝ)<2)).trans_le (hTips tip)
  have endpoint
      (tip right : Bool) (piece : Option Bool) (hp : j.1=actualEndpointProfileParent tip right piece)
      (hOff : w∉range (physicalMomentPoint a b χ)) :
      ∃ vW vE : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<x z.im}] w) (𝓝 vW) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | x z.im<z.re}] w) (𝓝 vE) := by
    have hB := actual_stopped_native_endpoint_profile_sorted_banks_of_physical_data
      E Q F M R tip Lip hLip F₁ F₂ D (C tip) (hF tip) hZ hρ hSmall (hdhi tip) (hAxis tip) stop (hStop tip)
      hCollar hρE gL c gU lL rL u₀ u₁ N G hq coef τ hX (R₀:=R₀) ell hu hh hb ha hb₂ hDegree hχ hEnds hRight
      HT HS htModel htMiddle right j piece hp (hRowN y hy) (Set.range Y) hEndpointMarks hCal (hCutOf hOff)
      hOff (hDhi tip) (hTips tip) hDepth (by rw [hρE]; exact hρb) hTiny hTurn hSeam
      (P.X i) e.castSucc.succ hY hXw
      (fun f t ht => (P.jets i f t ht).1.continuousAt.continuousWithinAt) (P.strict i)
      hd hClear.le hDensity (P.fibres i)
    obtain ⟨vW,hW⟩ := hB true
    obtain ⟨vE,hE⟩ := hB false
    exact ⟨vW.ofLp k,vE.ofLp k,hW k,hE k⟩
  cases hj' : j.1 with
  | inl par =>
    rcases par with ⟨tip,piece⟩
    cases piece with
    | inl circ =>
      have hOff := hOrig i e j hj (by intro t h; rw [hj'] at h; cases h) y hy
      have hCirc := actual_stopped_atlas_native_circle_row_sphere E M R j tip circ hj' x hRowN
      have hwC : ‖w-(E tip).chart.tip‖=ρ := (hCirc y hy).trans (hρE tip)
      obtain ⟨T,hPU,hPL,hPC,hSC⟩ := hD7 tip w hwC hCal hOff
      have hLo : y≠(E tip).chart.tip.im-ρ := fun hh => hCal (by simpa only [w,cartPoint_im,hh] using (hCircleMarks tip).1)
      have hHi : y≠(E tip).chart.tip.im+ρ := fun hh => hCal (by simpa only [w,cartPoint_im,hh] using (hCircleMarks tip).2)
      have hB := actual_stopped_H_native_circle_sorted_ordinary_banks_of_D7 E Q F F₁ F₂
        (fun t => (D t).Z₁) q p a b u h R₀ lam d ε ρ χ coef ell tip M R j circ hj' T B
        (by
          have hqR : 0<(q:ℝ) := by exact_mod_cast hq
          exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1))
        HTO HSO (CT tip) hρ.1 hρE hρR hWidth hLower hUpper hSeam (sep tip) hUC hCutρ
        x hy ((P.jets i e.castSucc.succ y hy).1.continuousAt) hRowN hLo hHi
        (hCutOf hOff) hPU hPL hPC hSC k
      exact ⟨_,_,hB.1,hB.2⟩
    | inr opt =>
      cases opt with
      | none =>
        exact actual_stopped_H_native_ray_sorted_ordinary_banks_of_physical_data E Q F
          hq τ hX coef hρ.1.le hb hu HT HS hχ hEnds hRight hEven hDeriv M R j tip hj'
          F₁ F₂ (fun t => (D t).Z₁) (CT tip) hρE hTip (hOut tip) hρ hSmall hPad hWidthR hSeam
          x hy (fun ht => Set.disjoint_left.mp (hGap i) ht (hRayMarks tip)) hRowN ell k hd hClear hDensity
      | some collar =>
        let right := endpointLensUpper tip collar
        have hP : j.1=actualEndpointProfileParent tip right none := by
          rw [hj']
          cases tip <;> cases collar <;> rfl
        have hOff := hOrig i e j hj (by intro t h; rw [hj'] at h; cases h) y hy
        exact endpoint tip right none hP hOff
  | inr par =>
    rcases par with ⟨right,part⟩
    have hOff := hOrig i e j hj (by intro t h; rw [hj'] at h; cases h) y hy
    cases part with
    | inl piece =>
      rcases piece with ⟨tip,parallel⟩
      exact endpoint tip right (some parallel) hj' hOff
    | inr splice =>
      have hm := actual_stopped_atlas_native_middle_row_coordinate E Q M R j right splice hj'
        (N right) (G right) (hMiddleGraph right) x hRowN y hy
      have hYmid : y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) := by
        have hm' := hm.1
        rw [(hMiddleEnds right).1,(hMiddleEnds right).2] at hm'
        refine ⟨lt_of_le_of_ne hm'.1 ?_,lt_of_le_of_ne hm'.2 ?_⟩
        · intro hh
          exact hCal (by simpa only [w,cartPoint_im,←hh] using hSeamMarks false)
        · intro hh
          exact hCal (by simpa only [w,cartPoint_im,hh] using hSeamMarks true)
      obtain ⟨hC₀,hC₁,hCχ,hL,hR,hD⟩ := hMiddleRegular y hYmid
        (by simpa only [w,cartPoint_im] using hCal)
      have hD' (tip : Bool) : (E tip).ρ<‖w-(E tip).chart.tip‖ := by
        simpa only [w,hm.2] using hD right tip
      exact actual_stopped_native_middle_sorted_ordinary_banks_of_physical_data E Q F M R j right splice hj'
        (N right) (G right) (hMiddleGraph right) x hRowN hq coef τ hX ell hu hh hb hρ.1.le ha hb₂ hDegree
        hχ hEnds hRight HT HS (htMiddle right) hy hYmid hd hClear.le hDensity hD' (hCutOf hOff) hOff
        hC₀ hC₁ hCχ hL hR k

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_native_ordinary_banks_of_physical_families
