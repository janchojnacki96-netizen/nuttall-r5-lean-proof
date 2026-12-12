import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyActualReferenceWindowJets
import Nuttall.DeficitICauchyJoinedPhysicalDepthGate
import Nuttall.DeficitICauchyConjugateUpperBanks

/-! The true closed middle graph never lies on the original physical K:
use the actual chart-attained rail at each active splice, and the literal
±ρ rail in the center. The upper uses its own conjugated chart, not the
separately chosen physical lower chart. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open LensCommonCollar LensHorizontalOverlap LensGlobalBlend
open scoped Topology

noncomputable section
set_option autoImplicit false

private theorem d8ActualReference_joined_strict_offset
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (bank : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀:ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    ∀ y∈Icc l r, 0<sideSign bank*
      (joinedPhysical l r a w ρ bank χ (d8ActualOldHorizontalBank q Z false bank ρ) y-χ y) := by
  intro w y₀ l a r y hy
  have hW := d8AxisFixedWidth_admissible q
  have hG := d8Chart_axisWidthGuard D hW.1 hW.2
  simp only [neg_neg,one_mul] at hG
  have hx := d8ActualReference_windowJetData D hχ hρ y hy
  have hX : graphPoint (d8ActualOldHorizontalBank q Z false bank ρ) y∈horizontalImage q Z false bank ρ := by
    cases bank
    · exact hx.2.1
    · exact hx.1
  have hAxis : y∈axisHeights q Z := hG.2.2.2.2.2 y hy
  have d := d8JoinedPhysical_signedOffset_of_chart (tipUpper:=false) (right:=bank)
    (x:=d8ActualOldHorizontalBank q Z false bank ρ)
    (l:=l) (r:=r) (a:=a) (w:=w) (y:=y) D hχ hW.1 hρ
    (fun _ => ⟨hAxis,hX⟩)
  have hM : 0<q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  exact (mul_pos (lt_min (div_pos q.c₁_pos hM) zero_lt_one) hρ.1).trans_le d.1

private theorem d8ActualUpper_joined_strict_offset
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ→ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (bank : Bool) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let u₀ := (Zr (-(q.t₀:ℂ))).im
    let l := u₀+w
    let a := u₀+2*w
    let r := u₀+4*w
    let χr := fun u : ℝ => χ (-u)
    let xr := fun u : ℝ => d8ActualOldHorizontalBank q Z true bank ρ (-u)
    ∀ u∈Icc l r, 0<sideSign bank*(joinedPhysical l r a w ρ bank χr xr u-χr u) := by
  intro Zr w u₀ l a r χr xr u hu
  let Dr := d8Chart_conjugate D
  have hW := d8AxisFixedWidth_admissible q
  have H := d8Chart_axisWidthGuard Dr hW.1 hW.2
  simp only [neg_neg,one_mul] at H
  let u₁ := (Zr (-(q.t₁:ℂ))).im
  have hu₀ : u₀<u := (show u₀<l from H.1).trans_le hu.1
  have hu₁ : u<u₁ := lt_of_le_of_lt hu.2 (show r<u₁ from H.2.2.2.1)
  have hNear : axisHeights q Zr∈𝓝 u := by
    rw [Dr.axisHeights_eq_uIcc,uIcc_of_le ((hu₀.trans hu₁).le)]
    exact Icc_mem_nhds hu₀ hu₁
  have hEq := (d8Conj_upperJoined_eventuallyEq D hχ hρ bank hNear).eq_of_nhds
  change joinedPhysical l r a w ρ bank χr (d8ActualOldHorizontalBank q Zr false bank ρ) u =
    joinedPhysical l r a w ρ bank χr xr u at hEq
  rw [←hEq]
  exact d8ActualReference_joined_strict_offset Dr (d8ConjChart_axisGraph hχ) hρ bank u hu

theorem d8ActualStoppedMiddle_strict_bank_offset
    (E : Bool→CauchyLensEndpointAssemblyData) (q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {χ : ℝ→ℝ} {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax)
    (CL : Chart q (E false).chart.tip (F false) (F₁ false) (F₂ false) (E false).chart.Z (Z₁ false) (-1))
    (CU : Chart q (E true).chart.tip (F true) (F₁ true) (F₂ true) (E true).chart.Z (Z₁ true) 1)
    (hχ : ∀ tip, ∀ t∈Icc q.t₀ q.t₁,
      graphPoint χ ((E tip).chart.Z (-(t:ℂ))).im=(E tip).chart.Z (-(t:ℂ)))
    (bank : Bool) {y : ℝ}
    (hy : y∈Icc (d8ActualStoppedLensSeam E q false) (d8ActualStoppedLensSeam E q true)) :
    0<sideSign bank*(d8ActualStoppedLensMiddleAbscissa E q ρ χ bank y-χ y) := by
  let w := d8AxisFixedWidth q
  let yL := ((E false).chart.Z (-(q.t₀:ℂ))).im
  let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(q.t₀:ℂ))).im
  let lL := yL+w
  let rL := yL+4*w
  let lU := yU+w
  let rU := yU+4*w
  let gL := joinedPhysical lL rL (yL+2*w) w ρ bank χ
    (d8ActualOldHorizontalBank q (E false).chart.Z false bank ρ)
  let gU := fun y : ℝ => joinedPhysical lU rU (yU+2*w) w ρ bank
    (fun t => χ (-t)) (fun t => d8ActualOldHorizontalBank q (E true).chart.Z true bank ρ (-t)) (-y)
  have hL : lL≤y := hy.1
  have hU : y≤ -yU-w := hy.2
  have hSel : d8ActualStoppedLensMiddleAbscissa E q ρ χ bank y =
      (if y≤rL then gL y else if -rU≤y then gU y else χ y+sideSign bank*ρ) := rfl
  rw [hSel]
  by_cases h₀ : y≤rL
  · rw [if_pos h₀]
    exact d8ActualReference_joined_strict_offset CL (hχ false) hρ bank y ⟨hL,h₀⟩
  · rw [if_neg h₀]
    by_cases h₁ : -rU≤y
    · rw [if_pos h₁]
      have hlU : lU≤ -y := by dsimp only [lU]; linarith only [hU]
      have hrU : -y≤rU := by linarith only [h₁]
      have hz := d8ActualUpper_joined_strict_offset CU (hχ true) hρ bank (-y) ⟨hlU,hrU⟩
      change 0<sideSign bank*(joinedPhysical lU rU (yU+2*w) w ρ bank
        (fun t => χ (-t)) (fun t => d8ActualOldHorizontalBank q (E true).chart.Z true bank ρ (-t))
          (-y)-χ y)
      simpa only [neg_neg] using hz
    · rw [if_neg h₁,add_sub_cancel_left]
      have hs : sideSign bank*sideSign bank=1 := by cases bank <;> norm_num [sideSign]
      rw [←mul_assoc,hs,one_mul]
      exact hρ.1

end
end Nuttall.DeficitI
