import Nuttall.DeficitIPhysicalUpperExitCommonHTrace

/-! Pointwise gluing of the two ordinary branches. Equality of the
limits is not used to claim analyticity. The predicate can be the true
upward vertical's west side, with the axis assigned to the east
extension. -/
namespace Nuttall.DeficitI
open Complex Filter Set
open Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 900000 in
theorem physical_upper_exit_piecewise_H_continuousAt
    {X : Type*} [TopologicalSpace X] {x₀ : X} (west : Set X) [DecidablePred (· ∈ west)]
    {Splus Sminus : X → Matrix (Fin 1) (Fin 2) ℂ}
    {P : X → Matrix (Fin 2) (Fin 2) ℂ} {c : X → ℂ}
    (hSp : ContinuousAt Splus x₀) (hSm : ContinuousAt Sminus x₀)
    (hP : ContinuousAt P x₀) (hc : ContinuousAt c x₀)
    (hdet : (P x₀).det ≠ 0)
    (hjump : Splus x₀ = Sminus x₀*d7ExitShear (c x₀)) :
    let Hp := fun x => Splus x*(P x*d7ExitShear (c x))⁻¹
    let Hm := fun x => Sminus x*(P x)⁻¹
    ContinuousAt (west.piecewise Hp Hm) x₀ := by
  intro Hp Hm
  let J := fun x => d7ExitShear (c x)
  have hJCont : Continuous d7ExitShear := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hJ : ContinuousAt J x₀ := hJCont.continuousAt.comp hc
  have hdetJ : (J x₀).det=1 := d7ExitShear_det _
  have hdetp : (P x₀*J x₀).det ≠ 0 := by
    rw [Matrix.det_mul,hdetJ,mul_one]
    exact hdet
  have hPc : ContinuousAt (fun x => P x*J x) x₀ := hP.mul hJ
  let Pp : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => P x*J x
  let inv : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun M => M⁻¹
  have hIp₀ : Tendsto inv (𝓝 (Pp x₀)) (𝓝 ((Pp x₀)⁻¹)) :=
    physical_matrix_inverse_continuousAt hdetp
  have hIm₀ : Tendsto inv (𝓝 (P x₀)) (𝓝 ((P x₀)⁻¹)) :=
    physical_matrix_inverse_continuousAt hdet
  have hPp : Tendsto Pp (𝓝 x₀) (𝓝 (Pp x₀)) := hPc
  have hPm : Tendsto P (𝓝 x₀) (𝓝 (P x₀)) := hP
  have hIp : ContinuousAt (fun x => (P x*J x)⁻¹) x₀ := hIp₀.comp hPp
  have hIm : ContinuousAt (fun x => (P x)⁻¹) x₀ := hIm₀.comp hPm
  let op : Matrix (Fin 1) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (Fin 1) (Fin 2) ℂ := fun p => p.1*p.2
  have hop : Continuous op := continuous_fst.matrix_mul continuous_snd
  have hHp : ContinuousAt Hp x₀ :=
    hop.continuousAt.comp (hSp.prodMk hIp)
  have hHm : ContinuousAt Hm x₀ :=
    hop.continuousAt.comp (hSm.prodMk hIm)
  have hUnit : IsUnit (J x₀).det := by rw [hdetJ]; exact isUnit_one
  have hInv : J x₀*(J x₀)⁻¹=1 := Matrix.mul_nonsing_inv _ hUnit
  have hBoth : Hp x₀ = Hm x₀ := by
    change Splus x₀*(P x₀*J x₀)⁻¹=Sminus x₀*(P x₀)⁻¹
    rw [hjump,Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_assoc (Sminus x₀) (J x₀) (J x₀)⁻¹,
      hInv,Matrix.mul_one]
  have hAt : west.piecewise Hp Hm x₀ = Hm x₀ := by
    by_cases h : x₀ ∈ west <;> simp [Set.piecewise,h,hBoth]
  change Tendsto (west.piecewise Hp Hm) (𝓝 x₀) (𝓝 (west.piecewise Hp Hm x₀))
  rw [hAt]
  have hpT : Tendsto Hp (𝓝 x₀) (𝓝 (Hm x₀)) := by rw [← hBoth]; exact hHp
  have hmT : Tendsto Hm (𝓝 x₀) (𝓝 (Hm x₀)) := hHm
  apply tendsto_def.mpr
  intro V hV
  filter_upwards [hpT.eventually hV,hmT.eventually hV] with x hp hm
  change west.piecewise Hp Hm x ∈ V
  by_cases hx : x ∈ west
  · rw [Set.piecewise,if_pos hx]
    change Hp x ∈ V at hp
    exact hp
  · rw [Set.piecewise,if_neg hx]
    change Hm x ∈ V at hm
    exact hm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_exit_piecewise_H_continuousAt
