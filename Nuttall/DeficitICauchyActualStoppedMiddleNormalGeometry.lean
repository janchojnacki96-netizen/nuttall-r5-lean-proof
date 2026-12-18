import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyActualFixedWindowOffsetsFromK
import Nuttall.DeficitICauchyActualReferenceJoinedDerivatives
import Nuttall.DeficitICauchyActualUpperRegularGraph
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The actual three native middle height bands supply the graph
inputs to the stopped H normal-bank theorem. This uses only the
two fixed physical endpoint charts, the original-height graph,
the checked joined restrictions, and the already signed offsets. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap LensGlobalBlend LensEndpointAngles
open scoped Topology

set_option autoImplicit false

set_option maxHeartbeats 2500000 in
theorem d8ActualStoppedMiddle_native_normal_geometry
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (b ρ : ℝ) (χ : ℝ → ℝ)
    (CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (E false).chart.Z (Z₁ false) (-1))
    (CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (E true).chart.Z (Z₁ true) 1)
    (hCL : (E false).chart.tip.im= -b) (hCU : (E true).chart.tip.im=b) (hDepth : Q.V*Q.S≤b)
    (hρ : ρ∈Ioc 0 Q.ρmax)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    (hAxis : ∀ tip, ∀ r∈Icc Q.t₀ Q.t₁,
        graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im=(E tip).chart.Z (-(r:ℂ)))
    (hχ : ∀ y∈Ioo (-b) b, DifferentiableAt ℝ χ y) :
    let w := d8AxisFixedWidth Q
    let ZL := (E false).chart.Z
    let ZU := (E true).chart.Z
    let yL := (ZL (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn ZU) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let lower := fun right => joinedPhysical lL rL aL w ρ right χ
      (d8ActualOldHorizontalBank Q ZL false right ρ)
    let middle := fun right y => χ y+sideSign right*ρ
    let upper := fun right y => joinedPhysical lU rU aU w ρ right (fun y => χ (-y))
      (fun y => d8ActualOldHorizontalBank Q ZU true right ρ (-y)) (-y)
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let lo (j : Option Bool) : ℝ := match j with
      | some false => lL
      | none => rL
      | some true => -rU
    let hi (j : Option Bool) : ℝ := match j with
      | some false => rL
      | none => -rU
      | some true => -lU
    let g (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => lower right
      | none => middle right
      | some true => upper right
    ∀ j : Option Bool,
      lo j≤hi j ∧ d8ActualStoppedLensSeam E Q false≤lo j ∧
      hi j≤d8ActualStoppedLensSeam E Q true ∧
      (∀ right, EqOn (G right) (g right j) (Icc (lo j) (hi j))) ∧
      (∀ right, ∀ y∈Ioo (lo j) (hi j), DifferentiableAt ℝ (G right) y) ∧
      (∀ y∈Ioo (lo j) (hi j), ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧
        ContinuousAt χ y ∧ G false y<χ y ∧ χ y<G true y) := by
  intro w ZL ZU yL yU lL aL rL lU aU rU lower middle upper G lo hi g
  have hJ (right : Bool) : D8LipMiddleData (lower right) (middle right) (upper right)
      lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ:=ρ) CU CL hCU hCL hDepth χ right
  have hW : 0<w := (d8AxisFixedWidth_admissible Q).1
  have hSL : d8ActualStoppedLensSeam E Q false=lL := rfl
  have hSU : d8ActualStoppedLensSeam E Q true= -lU := by
    change -yU-w= -(yU+w)
    ring
  have hBB₀ : -b<lL := by
    have hx : -b≤yL := hCL ▸ hLower
    dsimp only [lL]
    linarith only [hx,hW]
  have hBB₁ : -lU<b := by
    have hx : -yU≤b := by
      change -(((d8ConjugateChartFn ((E true).chart.Z)) (-(Q.t₀:ℂ))).im)≤b
      rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
      exact hCU ▸ hUpper
    dsimp only [lU]
    linarith only [hx,hW]
  have hInt (j : Option Bool) : lo j≤hi j ∧ lL≤lo j ∧ hi j≤ -lU := by
    have hL := (hJ false).lower_order
    have hC := (hJ false).middle_order.le
    have hU := (hJ false).upper_order
    cases j with
    | none => exact ⟨hC,hL,hU⟩
    | some k =>
      cases k
      · exact ⟨hL,le_rfl,hC.trans hU⟩
      · exact ⟨hU,hL.trans hC,le_rfl⟩
  have hEq (j : Option Bool) (right : Bool) :
      EqOn (G right) (g right j) (Icc (lo j) (hi j)) := by
    have H := (hJ right).restrictions
    change EqOn (G right) (lower right) (Icc lL rL) ∧
      EqOn (G right) (middle right) (Icc rL (-rU)) ∧
      EqOn (G right) (upper right) (Icc (-rU) (-lU)) at H
    cases j with
    | none => exact H.2.1
    | some k =>
      cases k
      · exact H.1
      · exact H.2.2
  have hyχ (j : Option Bool) {y : ℝ} (hy : y∈Ioo (lo j) (hi j)) : y∈Ioo (-b) b :=
    ⟨hBB₀.trans (lt_of_le_of_lt (hInt j).2.1 hy.1),
      (hy.2.trans_le (hInt j).2.2).trans hBB₁⟩
  have hDerL (right : Bool) (y : ℝ) (hy : y∈Icc lL rL) :
      DifferentiableAt ℝ (lower right) y := by
    have H := d8ActualReference_windowHasDerivAt CL (hAxis false) hρ right
    exact (H y hy).1.differentiableAt
  have hDerU (right : Bool) (y : ℝ) (hy : y∈Icc (-rU) (-lU)) :
      DifferentiableAt ℝ (upper right) y := by
    let C := d8ActualUpper_regularGraph CU (hAxis true) hρ (R:=ρ) le_rfl right
    have H := C.curve_deriv y (C.compact_subset hy)
    have HP := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y H
    have hE : (fun s : ℝ => (graphPoint (upper right) s).re)=upper right := by
      funext s
      simp [graphPoint,Complex.mul_re]
    rw [←hE]
    exact HP.differentiableAt
  have hDiff (j : Option Bool) (right : Bool) (y : ℝ) (hy : y∈Ioo (lo j) (hi j)) :
      DifferentiableAt ℝ (G right) y := by
    have hp : DifferentiableAt ℝ (g right j) y := by
      have hc := (hχ y (hyχ j hy)).hasDerivAt.add_const (sideSign right*ρ)
      cases j with
      | none => exact hc.differentiableAt
      | some k =>
        cases k
        · exact hDerL right y (Ioo_subset_Icc_self hy)
        · exact hDerU right y (Ioo_subset_Icc_self hy)
    have hEv : ∀ᶠ v in 𝓝 y, v ∈ Icc (lo j) (hi j) :=
      Icc_mem_nhds hy.1 hy.2
    exact hp.congr_of_eventuallyEq (hEv.mono (fun _ hx => hEq j right hx))
  have hM : 0<Q.M := by
    unfold Scales.M
    positivity [Q.U_pos,Q.μ_pos]
  have hmin : (0 : ℝ) < min (Q.c₁ * ρ / Q.M) ρ :=
    lt_min (div_pos (mul_pos Q.c₁_pos hρ.1) hM) hρ.1
  have hSign (j : Option Bool) (right : Bool) (y : ℝ) (hy : y∈Icc (lo j) (hi j)) :
      0<sideSign right*(G right y-χ y) := by
    rw [hEq j right hy]
    cases j with
    | none =>
      change 0<sideSign right*((χ y+sideSign right*ρ)-χ y)
      have hs : sideSign right*sideSign right=1 := by cases right <;> norm_num [sideSign]
      rw [add_sub_cancel_left,←mul_assoc,hs,one_mul]
      exact hρ.1
    | some k =>
      cases k
      · exact hmin.trans_le (d8_actual_lower_joined_fixed_window_offset_K CL
          (hAxis false) hρ right y hy)
      · exact hmin.trans_le (d8_actual_upper_joined_fixed_window_offset_K CU
          (hAxis true) hρ right y hy)
  intro j
  have hLo : d8ActualStoppedLensSeam E Q false≤lo j := by
    rw [hSL]
    exact (hInt j).2.1
  have hHi : hi j≤d8ActualStoppedLensSeam E Q true := by
    rw [hSU]
    exact (hInt j).2.2
  refine ⟨(hInt j).1,hLo,hHi,hEq j,hDiff j,?_⟩
  intro y hy
  have hLeft := hSign j false y (Ioo_subset_Icc_self hy)
  have hRight := hSign j true y (Ioo_subset_Icc_self hy)
  refine ⟨(hDiff j false y hy).continuousAt,(hDiff j true y hy).continuousAt,
    (hχ y (hyχ j hy)).continuousAt,?_,?_⟩
  · rw [show sideSign false = (-1 : ℝ) by simp [sideSign]] at hLeft
    linarith only [hLeft]
  · rw [show sideSign true = (1 : ℝ) by simp [sideSign]] at hRight
    linarith only [hRight]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedMiddle_native_normal_geometry
