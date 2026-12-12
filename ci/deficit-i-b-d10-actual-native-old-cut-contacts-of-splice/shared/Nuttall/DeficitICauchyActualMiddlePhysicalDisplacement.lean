import Nuttall.DeficitICauchyActualMiddleBanksDisjoint
import Nuttall.DeficitICauchyJoinedPhysicalDepthGate

/-! Size of each actual stopped middle bank's displacement from the
same closed zero graph. Opposite-bank gap alone is insufficient.
The two old-chart splices use signed relative offsets, and the
literal center is a translation of size ρ. -/

noncomputable section

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

namespace Nuttall.DeficitI

private theorem d8ActualLowerWindow_individual_signed
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im = Z (-(t:ℂ)))
    {ρ : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (right : Bool) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀:ℂ))).im
    let l := y₀+w
    let r := y₀+4*w
    let a := y₀+2*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let x := d8ActualOldHorizontalBank q Z false right ρ
    ∀ y∈Icc l r,
      α*ρ ≤ sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y) ∧
        sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y)≤β*ρ := by
  intro w y₀ l r a α β x y hy
  let y₁ := (Z (-(q.t₁:ℂ))).im
  have hW := d8AxisFixedWidth_admissible q
  have hGuard := d8Chart_axisWidthGuard D hW.1 hW.2
  simp only [neg_neg,one_mul] at hGuard
  have hy₀ : y₀<y := (show y₀<l from hGuard.1).trans_le hy.1
  have hy₁ : y<y₁ := hy.2.trans_lt (show r<y₁ from hGuard.2.2.2.1)
  have hMem : y∈axisHeights q Z := by
    rw [D.axisHeights_eq_uIcc,uIcc_of_le ((hy₀.trans hy₁).le)]
    exact ⟨hy₀.le,hy₁.le⟩
  have hJet := d8ActualReference_windowJetData D hχ hρ y hy
  have hImg : graphPoint x y ∈ horizontalImage q Z false right ρ := by
    cases right
    · exact hJet.2.1
    · exact hJet.1
  exact d8JoinedPhysical_signedOffset_of_chart
    (tipUpper:=false) (right:=right) (x:=x) (l:=l) (r:=r) (a:=a) (w:=w) (y:=y) D hχ hW.1 hρ
      (fun _ => ⟨hMem,hImg⟩)

set_option maxHeartbeats 1800000 in
theorem d8ActualFixedWindow_middle_signed_and_absolute_displacement
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ : ℝ} (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q W false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let c := fun right y => χ y+sideSign right*ρ
    let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (c right) (gU right)
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    ∀ right y, y∈Icc lL (-lU) →
      (α*ρ≤sideSign right*(G right y-χ y) ∧ sideSign right*(G right y-χ y)≤β*ρ) ∧
      (α*ρ≤|G right y-χ y| ∧ |G right y-χ y|≤β*ρ) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c G α β right y hy
  have hT : D8LipMiddleData (gL right) (c right) (gU right) lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ:=ρ) DU DL hA hB hDepth χ right
  have hLow (hyL : y∈Icc lL rL) :
      α*ρ≤sideSign right*(gL right y-χ y) ∧ sideSign right*(gL right y-χ y)≤β*ρ :=
    d8ActualLowerWindow_individual_signed DL hχL hρ right y hyL
  have hUpper (hyU : y∈Icc (-rU) (-lU)) :
      α*ρ≤sideSign right*(gU right y-χ y) ∧ sideSign right*(gU right y-χ y)≤β*ρ := by
    let Zr := d8ConjugateChartFn Z
    let DUref := d8Chart_conjugate DU
    have hu : -y∈Icc lU rU :=
      ⟨by linarith only [hyU.2],by linarith only [hyU.1]⟩
    let y₁ := (Zr (-(q.t₁:ℂ))).im
    have hW := d8AxisFixedWidth_admissible q
    have hg := d8Chart_axisWidthGuard DUref hW.1 hW.2
    simp only [neg_neg,one_mul] at hg
    have hu₀ : yU < -y := (show yU<lU from hg.1).trans_le hu.1
    have hu₁ : -y<y₁ := hu.2.trans_lt (show rU<y₁ from hg.2.2.2.1)
    have hNear : axisHeights q Zr ∈ 𝓝 (-y) := by
      rw [DUref.axisHeights_eq_uIcc,uIcc_of_le ((hu₀.trans hu₁).le)]
      exact Icc_mem_nhds hu₀ hu₁
    let P₀ := joinedPhysical lU rU aU w ρ right (fun u => χ (-u))
      (d8ActualOldHorizontalBank q Zr false right ρ)
    have hE := (d8Conj_upperJoined_eventuallyEq DU hχU
      (l:=lU) (r:=rU) (a:=aU) (w:=w) hρ right hNear).eq_of_nhds
    have he : P₀ (-y)=gU right y := hE
    have H := d8ActualLowerWindow_individual_signed DUref (d8ConjChart_axisGraph hχU) hρ right (-y) hu
    change α*ρ≤sideSign right*(P₀ (-y)-χ (-(-y))) ∧
      sideSign right*(P₀ (-y)-χ (-(-y)))≤β*ρ at H
    simpa only [he,neg_neg] using H
  have hSigned : α*ρ≤sideSign right*(G right y-χ y) ∧
      sideSign right*(G right y-χ y)≤β*ρ := by
    by_cases hyL : y≤rL
    · have hy' : y∈Icc lL rL := ⟨hy.1,hyL⟩
      have hG : G right y=gL right y := hT.restrictions.1 hy'
      rw [hG]
      exact hLow hy'
    · by_cases hyU : -rU≤y
      · have hy' : y∈Icc (-rU) (-lU) := ⟨hyU,hy.2⟩
        have hG : G right y=gU right y := hT.restrictions.2.2 hy'
        rw [hG]
        exact hUpper hy'
      · have hy' : y∈Icc rL (-rU) := ⟨(not_le.mp hyL).le,(not_le.mp hyU).le⟩
        have hG : G right y=c right y := hT.restrictions.2.1 hy'
        rw [hG]
        have hC : sideSign right*(c right y-χ y)=ρ := by
          cases right <;> simp [c,sideSign] <;> ring
        rw [hC]
        exact ⟨by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (min_le_right (q.c₁/q.M) 1) hρ.1.le,
          by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_right (q.c₁/q.m) 1) hρ.1.le⟩
  refine ⟨hSigned,?_⟩
  have hM : 0<q.M := by unfold Scales.M; positivity [q.U_pos,q.μ_pos]
  have hαρ : 0≤α*ρ :=
    mul_nonneg (le_min (div_nonneg q.c₁_pos.le hM.le) zero_le_one) hρ.1.le
  cases right
  · have H : α*ρ ≤ -(G false y-χ y) ∧ -(G false y-χ y)≤β*ρ := by
      simpa [sideSign] using hSigned
    have hy₀ : G false y-χ y ≤ 0 := by linarith only [H.1,hαρ]
    simpa only [abs_of_nonpos hy₀] using H
  · have H : α*ρ ≤ G true y-χ y ∧ G true y-χ y≤β*ρ := by
      simpa [sideSign] using hSigned
    have hy₀ := hαρ.trans H.1
    simpa only [abs_of_nonneg hy₀] using H


set_option maxHeartbeats 1800000 in
theorem d8ActualFixedWindow_middle_displacement
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ : ℝ} (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q W false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let c := fun right y => χ y+sideSign right*ρ
    let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (c right) (gU right)
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    ∀ right y, y∈Icc lL (-lU) →
      α*ρ≤|G right y-χ y| ∧ |G right y-χ y|≤β*ρ := by
  dsimp only
  intro right y hy
  exact (d8ActualFixedWindow_middle_signed_and_absolute_displacement
    DU DL hA hB hDepth hχL hχU hρ right y hy).2

set_option maxHeartbeats 1800000 in
theorem d8ActualFixedWindow_splice_signed_displacements
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {ρ : ℝ} (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q W false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    ∀ right,
      (∀ y ∈ Icc lL rL, α*ρ≤sideSign right*(gL right y-χ y) ∧
        sideSign right*(gL right y-χ y)≤β*ρ) ∧
      (∀ y ∈ Icc (-rU) (-lU), α*ρ≤sideSign right*(gU right y-χ y) ∧
        sideSign right*(gU right y-χ y)≤β*ρ) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU α β right
  have hLow (y : ℝ) (hyL : y∈Icc lL rL) :
      α*ρ≤sideSign right*(gL right y-χ y) ∧ sideSign right*(gL right y-χ y)≤β*ρ :=
    d8ActualLowerWindow_individual_signed DL hχL hρ right y hyL
  have hUpper (y : ℝ) (hyU : y∈Icc (-rU) (-lU)) :
      α*ρ≤sideSign right*(gU right y-χ y) ∧ sideSign right*(gU right y-χ y)≤β*ρ := by
    let Zr := d8ConjugateChartFn Z
    let DUref := d8Chart_conjugate DU
    have hu : -y∈Icc lU rU :=
      ⟨by linarith only [hyU.2],by linarith only [hyU.1]⟩
    let y₁ := (Zr (-(q.t₁:ℂ))).im
    have hW := d8AxisFixedWidth_admissible q
    have hg := d8Chart_axisWidthGuard DUref hW.1 hW.2
    simp only [neg_neg,one_mul] at hg
    have hu₀ : yU < -y := (show yU<lU from hg.1).trans_le hu.1
    have hu₁ : -y<y₁ := hu.2.trans_lt (show rU<y₁ from hg.2.2.2.1)
    have hNear : axisHeights q Zr ∈ 𝓝 (-y) := by
      rw [DUref.axisHeights_eq_uIcc,uIcc_of_le ((hu₀.trans hu₁).le)]
      exact Icc_mem_nhds hu₀ hu₁
    let P₀ := joinedPhysical lU rU aU w ρ right (fun u => χ (-u))
      (d8ActualOldHorizontalBank q Zr false right ρ)
    have hE := (d8Conj_upperJoined_eventuallyEq DU hχU
      (l:=lU) (r:=rU) (a:=aU) (w:=w) hρ right hNear).eq_of_nhds
    have he : P₀ (-y)=gU right y := hE
    have H := d8ActualLowerWindow_individual_signed DUref (d8ConjChart_axisGraph hχU) hρ right (-y) hu
    change α*ρ≤sideSign right*(P₀ (-y)-χ (-(-y))) ∧
      sideSign right*(P₀ (-y)-χ (-(-y)))≤β*ρ at H
    simpa only [he,neg_neg] using H
  exact ⟨hLow,hUpper⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualFixedWindow_middle_signed_and_absolute_displacement
#print axioms Nuttall.DeficitI.d8ActualFixedWindow_middle_displacement

#print axioms Nuttall.DeficitI.d8ActualFixedWindow_splice_signed_displacements
