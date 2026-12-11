import Nuttall.DeficitICauchyActualReferenceJoinedDerivatives
import Nuttall.DeficitICauchyArclengthParam

/-! A fixed actual lower graph as regular data on a strictly wider
interval. The old bank and the central translate give true jets
outside the closed splice; the speed and acceleration caps are needed
only on its original compact support. -/

noncomputable section

open Complex Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Canonical real jets throughout the open actual axis band, not
just on the compact splice. Below the left guard use the real old
physical bank and above the right guard use the real central translate. -/
theorem d8ActualReference_axisBandHasDerivAt
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let y₁ := (Z (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let x := d8ActualOldHorizontalBank q Z false right ρ
    let G := joinedPhysical l r a w ρ right χ x
    ∀ u ∈ Ioo y₀ y₁, HasDerivAt G (deriv G u) u ∧
      HasDerivAt (deriv G) (deriv (deriv G) u) u := by
  intro w y₀ y₁ l a r x G u hu
  have hw := d8AxisFixedWidth_admissible q
  have hGuard := d8Chart_axisWidthGuard D hw.1 hw.2
  simp only [neg_neg,one_mul] at hGuard
  have hla : l < a := hGuard.2.1
  have harW : a+w < r := hGuard.2.2.1
  have har : a < r := lt_of_lt_of_le (lt_add_of_pos_right a hw.1) harW.le
  have hNear : axisHeights q Z ∈ 𝓝 u := by
    rw [D.axisHeights_eq_uIcc,uIcc_of_le ((hu.1.trans hu.2).le)]
    exact Icc_mem_nhds hu.1 hu.2
  have hMem : u ∈ axisHeights q Z := mem_of_mem_nhds hNear
  obtain ⟨t,ht,hTu⟩ := hMem
  have hTu' : (Z (-(t : ℂ))).im = u := hTu
  by_cases hL : u < l
  · have he : G =ᶠ[𝓝 u] x := by
      filter_upwards [Iio_mem_nhds (hL.trans hla)] with z hz
      exact joinedPhysical_eq_left right hw.1 har hz.le
    have hOld := (d8ActualOldHorizontalBank_graphJet (tipUpper := false) D hχ hρ ht right).2
    have HX : D8RealJetBoundAt x (deriv x) (deriv (deriv x) u) u
        (q.U/q.m) (q.K*(1+(q.U/q.m)^2)/q.m) := by
      rw [← hTu']
      exact hOld
    exact ⟨(HX.localDerivative.self_of_nhds.congr_of_eventuallyEq he).differentiableAt.hasDerivAt,
      (HX.next.congr_of_eventuallyEq he.deriv).differentiableAt.hasDerivAt⟩
  · by_cases hU : r < u
    · have he : G =ᶠ[𝓝 u] (fun z => χ z+sideSign right*ρ) := by
        filter_upwards [Ioi_mem_nhds (harW.trans hU)] with z hz
        exact joinedPhysical_eq_right right hw.1 hla hz.le
      have HC : D8RealJetBoundAt χ (deriv χ) (deriv (deriv χ) u) u
          (q.U/q.m) (q.K*(1+(q.U/q.m)^2)/q.m) := by
        rw [← hTu']
        apply d8ChartAxis_centralGraphJet D hχ ht
        rwa [hTu']
      have hD : deriv G =ᶠ[𝓝 u] deriv χ := he.deriv.trans <|
        HC.localDerivative.mono fun z hz => (hz.add_const _).deriv
      exact ⟨((HC.localDerivative.self_of_nhds.add_const _).congr_of_eventuallyEq
        he).differentiableAt.hasDerivAt,(HC.next.congr_of_eventuallyEq hD).differentiableAt.hasDerivAt⟩
    · exact d8ActualReference_windowHasDerivAt D hχ hρ right u
        ⟨le_of_not_gt hL,le_of_not_gt hU⟩

/-- For an original-height graph the native velocity is g′+i. The
strict real jets on the ambient interval and the compact caps are
separate inputs, so the latter need not hold outside the support. -/
theorem d8HeightGraph_regular_of_trueJets
    {g : ℝ → ℝ} {lo a b hi B K : ℝ} (hla : lo < a) (hab : a ≤ b) (hbh : b < hi)
    (hD : ∀ u ∈ Ioo lo hi, HasDerivAt g (deriv g u) u ∧
      HasDerivAt (deriv g) (deriv (deriv g) u) u)
    (hB : ∀ u ∈ Icc a b, |deriv g u| ≤ B)
    (hK : ∀ u ∈ Icc a b, |deriv (deriv g) u| ≤ K) :
    CauchyRegularCurveData (graphPoint g)
      (fun u => ((deriv g u : ℝ) : ℂ)+Complex.I)
      (fun u => ((deriv (deriv g) u : ℝ) : ℂ))
      lo a b hi 1 K (B+1) := by
  let v (u : ℝ) := ((deriv g u : ℝ) : ℂ)+Complex.I
  have hSpeed (u : ℝ) : 1 ≤ ‖v u‖ := by
    simpa [v] using Complex.abs_im_le_norm (v u)
  refine ⟨hla,hab,hbh,?_,?_,
    fun u _ => norm_pos_iff.mp (zero_lt_one.trans_le (hSpeed u)),by norm_num,
    fun u _ => hSpeed u,?_,?_⟩
  · intro u hu
    have h₂ : HasDerivAt (fun t : ℝ => (t : ℂ)*Complex.I) Complex.I u := by
      simpa only [Complex.real_smul,Complex.ofReal_one,one_mul] using
        (hasDerivAt_id' u).smul_const Complex.I
    exact ((hD u hu).1.ofReal_comp).add h₂
  · intro u hu
    exact ((hD u hu).2.ofReal_comp).add_const Complex.I
  · intro u hu
    change ‖((deriv g u : ℝ) : ℂ)+Complex.I‖ ≤ B+1
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    exact add_le_add (hB u hu) le_rfl
  · intro u hu
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hK u hu

/-- Actual original-height unit-speed construction input on either
physical lower bank. Its compact velocity and acceleration agree
literally with the already checked weighted cross-window operator. -/
theorem d8ActualReference_regularGraph
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let y₁ := (Z (-(q.t₁ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let x := d8ActualOldHorizontalBank q Z false right ρ
    let G := joinedPhysical l r a w ρ right χ x
    CauchyRegularCurveData (graphPoint G)
      (fun u => ((deriv G u : ℝ) : ℂ)+Complex.I)
      (fun u => ((deriv (deriv G) u : ℝ) : ℂ))
      y₀ l r y₁ 1 KP (BP+1) := by
  intro w y₀ y₁ l a r β B K BP KP x G
  have hw := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard D hw.1 hw.2
  simp only [neg_neg,one_mul] at H
  have hL : y₀ < l := H.1
  have hU : r < y₁ := H.2.2.2.1
  have hlr : l ≤ r := by
    have h₁ : l < a := H.2.1
    have h₂ : a+w < r := H.2.2.1
    have h₃ : 0 < w := hw.1
    linarith only [h₁,h₂,h₃]
  have hCap := d8ActualJoinedReference_tamePair_of_chart D hχ hρ hR
  refine d8HeightGraph_regular_of_trueJets hL hlr hU
    (d8ActualReference_axisBandHasDerivAt D hχ hρ right) ?_ ?_
  · intro u hu
    have H₀ := hCap.2.2.2.2 u hu
    cases right
    · exact H₀.2.2.2.1
    · exact H₀.2.2.1
  · intro u hu
    have H₀ := hCap.2.2.2.2 u hu
    cases right
    · exact H₀.2.2.2.2.2
    · exact H₀.2.2.2.2.1

end Nuttall.DeficitI
