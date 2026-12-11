import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIMellinActualOuterLipHJump
import Nuttall.DeficitICauchyFiniteFaceFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open SzegoLocalTubeBound JumpAlgebra
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Entire weighted upward jump at either *true* physical middle lip.
This uses both its ordinary exterior and lens banks, not the
single lens bank from the two inner faces. Physical upward Plus is
left on either lip: outside→some true at the left lip, some false→
outside at the right. No arclength or unsigned convention enters. -/
theorem actual_mellin_middle_lip_weighted_additive_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ) (hαβ : α≤β)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hLeft : ∀ y∈Icc α β, a≤χ y-ρ)
    (hχ₁C : ContinuousOn (deriv χ) (Icc α β))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (leftLip : Bool) (w : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let χd := fun y => if leftLip then χ y-ρ else χ y+ρ
    let rP : Option Bool := if leftLip then none else some false
    let rM : Option Bool := if leftLip then some true else none
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let D := fun z =>
      let f := Complex.exp (weightLog d z)
      let φ := phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let N := actualD7OuterUnit a b d χ (deriv χ) z
      (N:Mat2)*lower (f⁻¹*Complex.exp (-((q:ℂ)*φ)))*(↑N⁻¹:Mat2)-1
    let P := fun y : ℝ => (χd y:ℂ)+(y:ℂ)*I
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc α β, P y≠w) →
    ∀ j : Fin 2,
      graphUpward (fun z => H rP z j/(z-w)) α β χd (deriv χ) -
        graphUpward (fun z => H rM z j/(z-w)) α β χd (deriv χ) =
      ∫ y in α..β, (((deriv χ y:ℝ):ℂ)+I)*((H rM (P y) ᵥ* D (P y)) j/(P y-w)) := by
  intro ε d ell χd rP rM H D P hdEq hClearA hg hw j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hBand : Icc α β ⊆ Ioo (-b) b := by
    intro y hy
    have Hy := hY hy
    exact ⟨by linarith only [Hy.1,hρ],by linarith only [Hy.2,hρ]⟩
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hC : ContinuousOn χ (Icc α β) := hχ.mono (hBand.trans Ioo_subset_Icc_self)
  have hXc : ContinuousOn χd (Icc α β) := by
    cases leftLip
    · exact hC.add continuousOn_const
    · exact hC.sub continuousOn_const
  have hP : ContinuousOn P (Icc α β) :=
    (Complex.continuous_ofReal.comp_continuousOn hXc).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hR (y : ℝ) : (P y).re=χd y := by simp [P,Complex.add_re,Complex.mul_re]
  have hI (y : ℝ) : (P y).im=y := by simp [P,Complex.add_im,Complex.mul_im]
  have hEqN (z : ℂ) :
      (↑(actualD7OuterUnit a b d χ (deriv χ) z)⁻¹:Mat2)=
        physicalMellinOuterModelInv a b d χ z := rfl
  have hRaw (z : ℂ) : H rP z = H rM z ᵥ* (D z+1) := by
    have Z := actual_mellin_outer_lip_H_pointwise_jump q p a b u h R lam d ε χ c ell z leftLip
    simpa only [H,D,rP,rM,hEqN,sub_add_cancel] using Z
  have hAdd (z : ℂ) : (H rP z j-H rM z j)=(H rM z ᵥ* D z) j := by
    have H' := congrArg (fun v : Row2 => v j) (hRaw z)
    change H rP z j=(H rM z ᵥ* (D z+1)) j at H'
    rw [Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply] at H'
    rw [H']
    abel
  have hHC (r : Option Bool) (y : ℝ) (hy : y∈Icc α β) : ContinuousAt (H r) (P y) := by
    have hNear : (P y).re≠χ (P y).im := by
      rw [hR,hI]
      cases leftLip
      · exact (lt_add_of_pos_right (χ y) hρ).ne'
      · exact (sub_lt_self (χ y) hρ).ne
    have hCut : P y∉curvedCut b χ := fun H => hNear H.2
    have hOff : P y∉range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (hc|hr)
      · exact hCut hc
      · have hi := hr.2
        rw [hI] at hi
        rcases hi with h | h
        · exact (not_le_of_gt (hBand hy).1) h
        · exact (not_le_of_gt (hBand hy).2) h
    have hA : a≤(P y).re := by
      rw [hR]
      cases leftLip
      · exact (hRight _ (hBand hy)).le.trans (le_add_of_nonneg_right hρ.le)
      · exact hLeft y hy
    exact actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell r
      hu hh hb hρ.le ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS hdEq hClearA
      (hClearA.trans (mul_le_mul_of_nonneg_left hA hd.le)) hg
  have hJ (r : Option Bool) :
      IntervalIntegrable (fun y => (((deriv χ y:ℝ):ℂ)+I)*(H r (P y) j/(P y-w))) volume α β := by
    apply ContinuousOn.intervalIntegrable_of_Icc hαβ
    have hD' : ContinuousOn (fun y => (((deriv χ y:ℝ):ℂ)+I)) (Icc α β) :=
      (Complex.continuous_ofReal.comp_continuousOn hχ₁C).add continuousOn_const
    have hHr : ContinuousOn (fun y => H r (P y) j) (Icc α β) := by
      intro y hy
      exact ((continuous_apply j).continuousAt.comp (hHC r y hy)).comp_continuousWithinAt (hP y hy)
    have hQ : ContinuousOn (fun y => H r (P y) j/(P y-w)) (Icc α β) :=
      hHr.div (hP.sub continuousOn_const) (fun y hy => sub_ne_zero.mpr (hw y hy))
    exact hD'.mul hQ
  let fP : ℂ→ℂ := fun z => H rP z j/(z-w)
  let fM : ℂ→ℂ := fun z => H rM z j/(z-w)
  have hBank : graphUpward fP α β χd (deriv χ) - graphUpward fM α β χd (deriv χ) =
      ∫ y in α..β, (((deriv χ y:ℝ):ℂ)+I)*(fP (P y)-fM (P y)) :=
    graphFlux_upward_bank_pair fP fM α β χd (deriv χ) (hJ rP) (hJ rM)
  change graphUpward fP α β χd (deriv χ) - graphUpward fM α β χd (deriv χ) =
    ∫ y in α..β, (((deriv χ y:ℝ):ℂ)+I)*((H rM (P y) ᵥ* D (P y)) j/(P y-w))
  rw [hBank]
  apply intervalIntegral.integral_congr
  intro y _
  let z := P y
  change (((deriv χ y:ℝ):ℂ)+I)*(H rP z j/(z-w)-H rM z j/(z-w)) =
    (((deriv χ y:ℝ):ℂ)+I)*((H rM z ᵥ* D z) j/(z-w))
  rw [← sub_div,hAdd]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_lip_weighted_additive_flux
