import Nuttall.DeficitIPhysicalTipHActual
import Nuttall.DeficitICauchyJoinedTipFlux

/-! Apply the exact physical tip half-power cap on the actual
small arcs centered at either cut endpoint. There is no removable
singularity claim here and no presumed cancellation of jumps. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section

theorem closingArcIntegral_physicalTip_H_tendsto_zero
    {ι : Type*} {l : Filter ι}
    {H : ι → ℂ → Matrix (Fin 1) (Fin 2) ℂ}
    {a b : ℝ} (lower : Bool) {w : ℂ}
    {R α β : ι → ℝ} {L K : ℝ}
    (hw : cartPoint a (if !lower then b else -b) ≠ w)
    (hR : Tendsto R l (𝓝 0)) (hr : ∀ᶠ i in l, 0 < R i)
    (hK : 0 ≤ K)
    (hSpan : ∀ᶠ i in l, |β i - α i| ≤ L)
    (hPhysical :
      let A := cartPoint a (if !lower then b else -b)
      ∀ᶠ i in l, ∀ θ ∈ uIoc (α i) (β i),
        let x := circleMap A (R i) θ
        ‖H i x‖ ≤ K/‖x-A‖^(1/2:ℝ)) :
    let A := cartPoint a (if !lower then b else -b)
    Tendsto (fun i => closingArcIntegral (H i) A w (R i) (α i) (β i)) l (𝓝 0) := by
  intro A
  apply closingArcIntegral_joinedTip_of_quarter_factors
    (W := K) (A := 1) (B := 1) hw hR hr hK (by norm_num) (by norm_num) hSpan
  filter_upwards [hr,hPhysical] with i hi hphys θ hθ
  have hRad : ‖circleMap A (R i) θ-A‖ = R i := by
    rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos hi]
  have hCap := hphys θ hθ
  change ‖H i (circleMap A (R i) θ)‖ ≤ K/‖circleMap A (R i) θ-A‖^(1/2:ℝ) at hCap
  rw [hRad] at hCap
  refine hCap.trans_eq ?_
  rw [show (1/2:ℝ) = 1/4+1/4 by norm_num,Real.rpow_add hi]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.closingArcIntegral_physicalTip_H_tendsto_zero
