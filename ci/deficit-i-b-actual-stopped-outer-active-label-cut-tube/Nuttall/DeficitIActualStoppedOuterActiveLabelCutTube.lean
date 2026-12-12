import Nuttall.DeficitIActualEndpointActiveLabelCutTube

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot
open LensCommonCollar LensPhysicalOrientation PhysicalCutClearance

/-- A single fixed, strictly nested cut-tube radius covers every active
literal *outer* lens label: both endpoint profiles and all three
middle blended pieces. The rail input is exactly the stock
d8ActualFixedWindow_middle_displacement upper bound. -/
theorem actual_stopped_outer_activeLabel_infDist_le
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool→ℂ→ℂ) {b ρ : ℝ} {χ : ℝ→ℝ}
    (C : ∀ tip : Bool, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ) :
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let β := max (Q.c₁/Q.m) 1
    let Λ := max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧ ∀ bank : Bool, |G bank y-χ y|≤β*ρ) →
    ∀ z : ℂ, d8ActualStoppedOuterLensLabel E Q ρ F χ z≠none →
      infDist z (curvedCut b χ)≤Λ*ρ := by
  classical
  intro yL yU G β Λ hMid z hAct
  have hLC : Q.V*(2*Q.C₁)≤Λ := (le_max_left _ _).trans (le_max_right (1:ℝ) _)
  have hLB : β≤Λ := max_le ((le_max_right _ _).trans (le_max_right (1:ℝ) _)) (le_max_left _ _)
  have hEnd (tip : Bool) (hChart : d8ActualStoppedEndpointChartRegion E Q F tip z)
      (hTag : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)≠none) :
      infDist z (curvedCut b χ)≤Λ*ρ := by
    have h := actual_endpoint_active_label_mem_physical_cut_tube E Q F F₁ F₂ Z₁ tip
      (C tip) hρ hSmall hLC (hAxis tip) hChart hTag
    change infDist z (curvedCut b χ)<Λ*ρ at h
    exact h.le
  by_cases hL : z.im<yL
  · have hBelow : z.im<d8ActualStoppedLensSeam E Q false := hL
    simp only [d8ActualStoppedOuterLensLabel,if_pos hBelow] at hAct
    split at hAct
    next hh =>
      exact hEnd false hh hAct
    next hh =>
      exact (hAct rfl).elim
  by_cases hU : yU<z.im
  · have hNotBelow : ¬ z.im<d8ActualStoppedLensSeam E Q false := hL
    have hAbove : d8ActualStoppedLensSeam E Q true<z.im := hU
    simp only [d8ActualStoppedOuterLensLabel,if_neg hNotBelow,if_pos hAbove] at hAct
    split at hAct
    next hh =>
      exact hEnd true hh hAct
    next hh =>
      exact (hAct rfl).elim
  have hY : z.im∈Icc yL yU := ⟨le_of_not_gt hL,le_of_not_gt hU⟩
  have ht : openedGraphLipRegion (G false) (G true) χ z≠none := by
    rw [←d8ActualStoppedOuterLensLabel_middle E Q F ρ χ hY]
    exact hAct
  have hRng : G false z.im≤z.re ∧ z.re≤G true z.im := by
    constructor
    · by_contra! h
      exact ht (by simp only [openedGraphLipRegion,if_pos (Or.inl h)])
    · by_contra! h
      exact ht (by simp only [openedGraphLipRegion,if_pos (Or.inr h)])
  have hD : |z.re-χ z.im|≤β*ρ := by
    have hW := (abs_le.mp ((hMid z.im hY).2 false)).1
    have hE := (abs_le.mp ((hMid z.im hY).2 true)).2
    exact abs_le.mpr ⟨by linarith only [hW,hRng.1],by linarith only [hE,hRng.2]⟩
  let k := cartPoint (χ z.im) z.im
  have hK : k∈curvedCut b χ := by
    change (cartPoint (χ z.im) z.im).im∈Icc (-b) b ∧
      (cartPoint (χ z.im) z.im).re=χ (cartPoint (χ z.im) z.im).im
    simp only [cartPoint_im,cartPoint_re]
    exact ⟨(hMid z.im hY).1,True.intro⟩
  have hk : z-k=((z.re-χ z.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp [k,Complex.sub_re,Complex.sub_im,cartPoint_im,cartPoint_re]
  have hi : infDist z (curvedCut b χ) ≤ dist z k := infDist_le_dist_of_mem hK
  rw [dist_eq_norm,hk,Complex.norm_real,Real.norm_eq_abs] at hi
  exact (hi.trans hD).trans (mul_le_mul_of_nonneg_right hLB hρ.le)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_outer_activeLabel_infDist_le
