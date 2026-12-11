import Nuttall.DeficitILensActualCircleChartGuards
import Nuttall.DeficitIAiryPhysicalInverseCompact
import Nuttall.DeficitIAiryActualCircleSectorTable
import Nuttall.DeficitIPhysicalTipHBoundedFactors

namespace Nuttall.DeficitI
open Complex Set Metric Filter TruncatedDeformation
open LensCommonCollar Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- Actual selected Airy factors are bounded on a whole neighborhood
of the regular physical circle point, including approach to the model
negative axis. The center chart uses the very same certified inverse.
A fixed-q lower scale follows from the nonzero chart value at the node. -/
theorem actual_regular_circle_ambient_chart_and_Airy_caps
    {q : ℕ} (hq : 0 < q) (Q : Scales) {A w₀ : ℂ}
    {chart F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ρ r : ℝ}
    (DC : Chart Q A chart F₁ F₂ Z Z₁ σ) (lower : Bool)
    (hρ : 0 < ρ) (hρR : ρ ≤ Q.R) (hρS : Q.U*ρ ≤ Q.S) (hr : 0 < r)
    (hCircle : ‖(if lower then conj w₀ else w₀)-A‖=ρ) :
    ∃ κ Tζ Cr CA : ℝ, 0 < κ ∧
      ∀ᶠ w in 𝓝 w₀,
        let wp := if lower then conj w else w
        let l := chart wp
        let z := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
        κ*r ≤ ‖z‖ ∧ ‖z‖ ≤ Tζ ∧ ‖d7Right z l.arg‖ ≤ Cr ∧
          ‖(physicalAiryMatrix z (d7CircleTableSector l.arg))⁻¹‖ ≤ CA := by
  let W := fun w : ℂ => if lower then conj w else w
  let ζ := fun w : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart (W w)
  have hW0 : W w₀ ∈ closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hCircle.le.trans hρR
  have hModel : chart (W w₀) ∈ closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    have H := DC.forward_norm_le_dist_tip hW0
    rw [show ‖W w₀-A‖=ρ from hCircle] at H
    exact H.trans hρS
  have hWne : W w₀ ≠ A := by
    intro H
    have H' : ‖W w₀-A‖=ρ := hCircle
    rw [H,sub_self,norm_zero] at H'
    exact hρ.ne' H'.symm
  have hlne : chart (W w₀) ≠ 0 := by
    intro H
    have H' := DC.left (W w₀) hW0 hModel
    rw [H,DC.zero] at H'
    exact hWne H'.symm
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hζne : ζ w₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqR _).ne') hlne
  have hζpos : 0 < ‖ζ w₀‖ := norm_pos_iff.mpr hζne
  have hW : Continuous W := by
    cases lower
    · exact continuous_id
    · exact Complex.continuous_conj
  have hζ : ContinuousAt ζ w₀ :=
    continuousAt_const.mul ((DC.forward _ hW0).1.continuousAt.comp hW.continuousAt)
  let κ := ‖ζ w₀‖/(2*r)
  let Tζ := ‖ζ w₀‖+1
  have hκ : 0 < κ := div_pos hζpos (mul_pos (by norm_num) hr)
  have hκr : κ*r=‖ζ w₀‖/2 := by
    unfold κ
    field_simp
  have hLower : ∀ᶠ w in 𝓝 w₀, ‖ζ w₀‖/2 < ‖ζ w‖ :=
    hζ.norm.eventually (Ioi_mem_nhds (by linarith))
  have hUpper : ∀ᶠ w in 𝓝 w₀, ‖ζ w‖ < Tζ :=
    hζ.norm.eventually (Iio_mem_nhds (by dsimp only [Tζ]; linarith))
  obtain ⟨CA,_,hCA⟩ := physicalAiryMatrix_inverse_bound_closedBall Tζ
  let Cr := Real.exp ((2/3:ℝ)*Tζ^(3/2:ℝ))
  refine ⟨κ,Tζ,Cr,CA,hκ,?_⟩
  filter_upwards [hLower,hUpper] with w hwL hwU
  intro wp l z
  have hZ : ‖z‖ ≤ Tζ := hwU.le
  refine ⟨hκr.trans_le hwL.le,hZ,?_,hCA _ _ hZ⟩
  exact physicalTip_d7Right_bound_closedChart hZ

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_circle_ambient_chart_and_Airy_caps
