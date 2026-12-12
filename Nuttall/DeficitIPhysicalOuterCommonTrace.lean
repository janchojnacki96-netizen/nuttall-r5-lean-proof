import Nuttall.DeficitIOuterModel
import Nuttall.DeficitISzegoLocalInfinity
import Nuttall.DeficitISzegoLocalTubeBound
import Mathlib.Topology.Instances.Matrix

/-! The actual outer prefactor has a common ordinary value wherever
the nonconvex physical tube stays off the true cut. Near the upper
vertical this is shared by both traces, not an assumed matrix trace. -/
namespace Nuttall.DeficitI

open Complex Filter Set
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open scoped Topology Matrix
noncomputable section

theorem physicalSzegoLocal_continuousAt_offCut
    {a b M L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) {w : ℂ}
    (hw : w ∈ U) (hoff : w ∉ curvedCut b χ) :
    ContinuousAt (szegoFunction a b χ χ' g) w := by
  have hU : U ∈ 𝓝 w := D.tube_open.mem_nhds hw
  have hO : (curvedCut b χ)ᶜ ∈ 𝓝 w :=
    (curvedCut_closed D.graph.graph_cont).isOpen_compl.mem_nhds hoff
  have hg : ContinuousAt g w := (D.analytic w (D.tube_subset hw)).continuousAt
  have hT : ContinuousAt (curvedRoot a b χ) w :=
    ((curvedRoot_holomorphic D.graph.height_pos D.graph.graph_cont
      D.graph.left_end D.graph.right_end (fun y hy => (D.graph.graph_value y hy).1))
      w hoff).continuousAt
  have hH : ContinuousAt (szegoH a b χ χ' g) w :=
    (D.szegoH_continuousOn w hw).continuousAt hU
  let E := fun z => g z/2+curvedRoot a b χ z*szegoH a b χ χ' g z
  have hCont : ContinuousAt E w := (hg.div_const 2).add (hT.mul hH)
  have hEq : szegoExponent a b χ χ' g =ᶠ[𝓝 w] E := by
    filter_upwards [hU,hO] with z hz ho
    exact D.szegoExponent_eq hz ho
  have hEx : ContinuousAt (szegoExponent a b χ χ' g) w := hCont.congr_of_eventuallyEq hEq
  exact Complex.continuous_exp.continuousAt.comp hEx

private theorem physicalGaugeInv_continuousAt {t : ℂ} (ht : t ≠ 0) :
    ContinuousAt JumpAlgebra.gaugeInv t := by
  have he (z : ℂ) : JumpAlgebra.gaugeInv z = Matrix.diagonal ![z,z⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hvec : ContinuousAt (fun z : ℂ => (![z,z⁻¹]:Fin 2 → ℂ)) t := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · change ContinuousAt (fun z : ℂ => z) t
      exact continuousAt_id
    · change ContinuousAt (fun z : ℂ => z⁻¹) t
      exact continuousAt_id.inv₀ ht
  rw [show JumpAlgebra.gaugeInv = fun z => Matrix.diagonal ![z,z⁻¹] from funext he]
  exact continuous_id.matrix_diagonal.continuousAt.comp hvec

private theorem physicalGauge_continuousAt {t : ℂ} (ht : t ≠ 0) :
    ContinuousAt JumpAlgebra.gauge t := by
  have he (z : ℂ) : JumpAlgebra.gauge z = JumpAlgebra.gaugeInv z⁻¹ := by
    simp [JumpAlgebra.gauge,JumpAlgebra.gaugeInv]
  rw [show JumpAlgebra.gauge = fun z => JumpAlgebra.gaugeInv z⁻¹ from funext he]
  exact (physicalGaugeInv_continuousAt (inv_ne_zero ht)).comp (continuousAt_id.inv₀ ht)

theorem physicalOuterModel_local_continuousAt_offCut
    {a b M L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) {w : ℂ}
    (hw : w ∈ U) (hoff : w ∉ curvedCut b χ) :
    let Dinf := SzegoInfinity.szegoInfinity a b χ χ' g
    let D₀ := szegoFunction a b χ χ' g
    ContinuousAt (fun z => outerModel Dinf (curvedGamma a b χ z) (D₀ z)) w := by
  intro Dinf D₀
  have hD₀ : ContinuousAt D₀ w := physicalSzegoLocal_continuousAt_offCut D hw hoff
  have hDne : D₀ w ≠ 0 := Complex.exp_ne_zero _
  have hΓ : ContinuousAt (curvedGamma a b χ) w :=
    (curvedGamma_global_diff D.graph.height_pos D.graph.graph_cont
      D.graph.left_end D.graph.right_end (fun y hy => (D.graph.graph_value y hy).1) hoff).continuousAt
  have hΓne : curvedGamma a b χ w ≠ 0 := curvedGamma_ne_zero a b χ w
  have hG : ContinuousAt (fun z => JumpAlgebra.gaugeInv (curvedGamma a b χ z)) w :=
    (physicalGaugeInv_continuousAt hΓne).comp hΓ
  have hDg : ContinuousAt (fun z => JumpAlgebra.gauge (D₀ z)) w :=
    (physicalGauge_continuousAt hDne).comp hD₀
  unfold outerModel outer0
  exact (continuousAt_const.mul ((continuousAt_const.mul hG).mul continuousAt_const)).mul hDg

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalSzegoLocal_continuousAt_offCut
#print axioms Nuttall.DeficitI.physicalOuterModel_local_continuousAt_offCut
