import Nuttall.DeficitIActualCollarConformalLipBanks
import Nuttall.DeficitILensEndpointActualExit

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI
open LensEndpointAngles LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- Strict radius in the unchanged model at an interior arclength point
of the literal collar. Also supplies its physical inverse chart identity. -/
theorem firstMode_actual_collar_interior_model_chart
    {A : ℂ} {Lc : ℂ → ℂ} {R S dlo dhi K ρ s : ℝ} {C : CauchyLensEndpointChart}
    (D : PhysicalEndpointInverseCertificate A Lc R S dlo dhi K)
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z = D.Z) (hCap : P.stop < S) (hs : s ∈ Ioo 0 P.len) :
    let l := lensRay P.side (P.curveIndex s)
    P.point s = D.Z l ∧ ‖l‖ < P.stop ∧ ‖l‖ < S ∧
    P.point s-A ∈ ball (0:ℂ) R ∧ Lc (P.point s-A) = l := by
  intro l
  have hsC : s ∈ Icc 0 P.len := Ioo_subset_Icc_self hs
  have hr := P.curveIndex_mem hsC
  have hr₀ := P.start_pos.trans_le hr.1
  have hEnd : P.curveIndex P.len = P.stop := P.regular.inverse_right
  have hmono : P.curveIndex s < P.curveIndex P.len :=
    P.regular.inverse_strictMonoOn hsC (show P.len ∈ Icc 0 P.len from ⟨hs.1.le.trans hs.2.le,le_rfl⟩) hs.2
  rw [hEnd] at hmono
  have hN : ‖l‖ = P.curveIndex s := by
    have hEq : l = lensPoint (P.curveIndex s) P.side (Real.pi/3) := by
      simp [l,lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    rw [hEq,lensPoint_norm _ _ _ hr₀.le]
  have hl : ‖l‖ < P.stop := hN.trans_lt hmono
  have hS := hl.trans hCap
  have hL : l ∈ closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right]; exact hS.le
  have hW : P.point s = D.Z l := by
    rw [P.point_index,CauchyLensEndpointChart.point,hZ,LensEndpointActualExit.airyDirection_mul_eq_lensRay]
  refine ⟨hW,hl,hS,?_,?_⟩
  · rw [hW]
    have hB := (D.right l hL).1
    change dist (D.Z l-A) 0<R
    rw [dist_zero_right,← dist_eq_norm]
    exact hB
  · rw [hW]
    exact (D.right l hL).2

end
end Nuttall.DeficitII
