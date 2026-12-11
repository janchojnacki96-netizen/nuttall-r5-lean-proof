import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitICauchyLensPhysicalTurn

/-! Each actual D27 circle cell is separated from the post-collar
turn and parallel arcs at that same endpoint. The inverse certificate
is used only on the lens points, not on any point of the circle. -/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- At an actual endpoint the post-collar part starts at model radius
`C₁*ρ`. Keeping the already intended choice `2*dhi ≤ C₁` places
this whole part at physical distance at least `4*ρ/5` from each
actual circle cell, without putting the circle inside the chart. -/
theorem CauchyLensEndpointAssemblyData.cell_transition_distance
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ r : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hdhi : 0 < dhi) (hC₁ : 2*dhi ≤ C₁)
    (side : Bool) (j : Fin 24) (s : ℝ)
    (hr : r ∈ Icc (C₁*E.ρ) S) :
    (4/5 : ℝ)*E.ρ ≤
      ‖D.Z (lensTransition E.ρ c₁ C₁ side r) - E.cellPoint j s‖ := by
  let q := lensTransition E.ρ c₁ C₁ side r
  let Uf := (10/9 : ℝ)*dhi
  have hUf : 0 < Uf := by dsimp only [Uf]; positivity
  have hC : 0 < C₁ := (by positivity : 0 < 2*dhi).trans_le hC₁
  have hrad : 0 ≤ r := (mul_nonneg hC.le E.ρ_pos.le).trans hr.1
  have hqN : ‖q‖ = r := lensPoint_norm r side _ hrad
  have hq : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hqN] using hr.2
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) S :=
    mem_closedBall_self (hrad.trans hr.2)
  have hZ := (D.distortion 0 hzero q hq).1
  rw [sub_zero,hqN,D.zero] at hZ
  have hfar : (9/5 : ℝ)*E.ρ ≤ r/Uf := by
    apply (le_div_iff₀ hUf).2
    calc
      _ = (2*dhi)*E.ρ := by dsimp only [Uf]; ring
      _ ≤ C₁*E.ρ := mul_le_mul_of_nonneg_right hC₁ E.ρ_pos.le
      _ ≤ r := hr.1
  have hR : ‖E.cellPoint j s - E.chart.tip‖ = E.ρ := by
    rw [CauchyLensEndpointAssemblyData.cellPoint,cauchyLensCircleCellPatch_angular]
    exact cauchyCirclePoint_norm_sub_center E.o_unit E.ρ_pos.le _ _
  have hΔ := norm_sub_norm_le (D.Z q - E.chart.tip) (E.cellPoint j s - E.chart.tip)
  rw [hR,sub_sub_sub_cancel_right] at hΔ
  change (4/5 : ℝ)*E.ρ ≤ ‖D.Z q - E.cellPoint j s‖
  have hfar' : (9/5 : ℝ)*E.ρ ≤ ‖D.Z q - E.chart.tip‖ := hfar.trans hZ
  linarith only [hΔ,hfar']

/-- The actual normalized Cauchy entries in both directions, with the
original D27 circle tangent and true extension arclength. The signs
are the physical source signs, not imposed by the distance estimate. -/
theorem CauchyLensEndpointAssemblyData.cell_transition_crossOperators
    (E : CauchyLensEndpointAssemblyData)
    {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ a b : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hdhi : 0 < dhi) (hC₁ : 2*dhi ≤ C₁)
    (side : Bool) (j : Fin 24) (ha : C₁*E.ρ ≤ a)
    (H : CauchyRegularCurveData (fun x => D.Z (lensTransition E.ρ c₁ C₁ side x))
      (d8PhysicalLensTurnD D.Z₁ E.ρ c₁ C₁ side)
      (d8PhysicalLensTurnDD D.Z₁ D.Z₂ E.ρ c₁ C₁ side)
      ((C₁*E.ρ)/2) a b S ((7/8 : ℝ)*dhi⁻¹)
      (d8LensTurnAccelCap dlo K E.ρ C₁) (d8LensTurnSpeedCap dlo))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁*E.ρ
    let v := d8PhysicalLensTurnD D.Z₁ E.ρ c₁ C₁ side
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (fun x => D.Z (lensTransition E.ρ c₁ C₁ side x)) v a (d/2) S
    let w := cauchyCurveArclengthTangent v a (d/2) S
    let δ := (4/5 : ℝ)*E.ρ
    let B := √(E.cellLen j*L)/(2*Real.pi*δ)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen j)) (Icc 0 L) (E.cellPoint j) γ w σ T ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 (E.cellLen j)) γ (E.cellPoint j) (E.cellVel j) τ V := by
  intro d v L γ w δ B
  have hδ : 0 < δ := by dsimp only [δ]; positivity [E.ρ_pos]
  have hL : CauchyFiniteArcData γ w L := H.arclengthParam.toFiniteArcData
  have hsep (s : ℝ) (_hs : s ∈ Icc 0 (E.cellLen j)) (t : ℝ) (ht : t ∈ Icc 0 L) :
      δ ≤ ‖γ t - E.cellPoint j s‖ := by
    let i := cauchyCurveArclengthInv v a (d/2) S t
    have hi : i ∈ Icc a b := H.inverse_mem ht
    change δ ≤ ‖D.Z (lensTransition E.ρ c₁ C₁ side i) - E.cellPoint j s‖
    exact E.cell_transition_distance D hdhi hC₁ side j s
      ⟨ha.trans hi.1,hi.2.trans H.right_open.le⟩
  have hsep' (t : ℝ) (ht : t ∈ Icc 0 L) (s : ℝ) (hs : s ∈ Icc 0 (E.cellLen j)) :
      δ ≤ ‖E.cellPoint j s - γ t‖ := by rw [norm_sub_rev]; exact hsep s hs t ht
  obtain ⟨T,hT,hTr⟩ := cauchySeparated_finite_arcs hσ (E.cellFinite j) hL hδ hsep
  obtain ⟨V,hV,hVr⟩ := cauchySeparated_finite_arcs hτ hL (E.cellFinite j) hδ hsep'
  refine ⟨T,V,hT,?_,hTr,hVr⟩
  exact hV.trans_eq (by dsimp only [B]; rw [mul_comm L (E.cellLen j)])

end
end Nuttall.DeficitI
