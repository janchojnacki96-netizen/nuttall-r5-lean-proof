import Nuttall.DeficitILensCentralDamping
import Nuttall.DeficitILensCentralTubeGeometry

/-! The physical signed phase, actual curved-cut tube, and distances
to both tips on one central horizontal displacement. No native
arc coverage is asserted by a conditional-on-membership bound. -/

noncomputable section

namespace Nuttall.DeficitI.ActualCentralLensGeometry

open Complex Set TruncatedDeformation CurvedRoot
open RightStripGlobalGraph RightStripGlobalGraphEnds PhysicalCutClearance
open LensCentralDamping LensCentralTubeGeometry

set_option maxHeartbeats 1200000 in
theorem exists_uniform_actual_central_lens_geometry_clearance {C E δ X : ℝ}
    (hδ : 0 < δ) (hE : 0 ≤ E) (hX : RightAnchor C E X) :
    ∃ s > 0, ∃ c > 0,
      ∀ {j : GraphParameter}, j∈centralParameterDomain C E δ →
      let p := j.1
      let y := setHeight j
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
      ∀ {ρ M κ Md : ℝ},
        0 < ρ → ρ ≤ 1 → ρ ≤ δ*endpointBMin C E →
        0 < κ → Md < M → Md*ρ ≤ s/2 →
        ∀ v : ℝ, κ*ρ ≤ |v| → |v| ≤ Md*ρ →
          let w := cartPoint (χ y+v) y
          w ∈ physicalCutTube (curvedCut (p 1) χ) (M*ρ) ∧ w ∉ curvedCut (p 1) χ ∧
            ρ ≤ ‖w-cartPoint (p 0) (p 1)‖ ∧ ρ ≤ ‖w-cartPoint (p 0) (-(p 1))‖ ∧
            (c*κ)*ρ^(3/2:ℝ) ≤ (Φ w).re := by
  obtain ⟨s,hs,H⟩ := exists_uniform_central_lens_clearance hδ hE hX
  let c := centralFloor s X (endpointRMax C)
  have hc : 0 < c := centralFloor_pos hs (endpointRMax_pos C)
  refine ⟨s,hs,c,hc,?_⟩
  intro j hj p y χ Φ ρ M κ Md hρ hρ₁ hρB hκ hMd hScale v hlo hhi w
  have hBox : j.1 ∈ Icc (RightStripBoundary.parameterLower C E)
      (RightStripBoundary.parameterUpper C E) := hj.1.1
  have hLo : RightStripBoundary.parameterLower C E ≤ j.1 := hBox.1
  have hbmin : endpointBMin C E ≤ p 1 := by
    simpa [RightStripBoundary.parameterLower,p] using hLo (1 : Fin 7)
  have hy : y ∈ Icc (-(p 1)+ρ) (p 1-ρ) :=
    central_parameter_height_tip_clearance hδ.le hρB hj (endpointBMin_pos hE).le hbmin
  have hv : v ≠ 0 := abs_pos.mp ((mul_pos hκ hρ).trans_le hlo)
  have hShift : |v| < M*ρ := hhi.trans_lt (mul_lt_mul_of_pos_right hMd hρ)
  obtain ⟨hTube,hOff,hUpper,hLower⟩ :=
    central_horizontal_point_tube_tip_clearance (a:=p 0) (χ:=χ) hρ hy hv hShift
  have hχ : χ y = centralGraphCoordinate X j :=
    closedZeroCoordinate_eq_normalized (X:=X) hE (centralParameterDomain_subset hδ hj)
  have hd : c*|v| ≤ (Φ w).re := by
    simpa only [w,hχ] using H j hj v hv (hhi.trans hScale)
  have hp : ρ^(3/2:ℝ) ≤ ρ := by
    calc
      ρ^(3/2:ℝ) ≤ ρ^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ₁ (by norm_num)
      _ = ρ := Real.rpow_one _
  refine ⟨hTube,hOff,hUpper,hLower,?_⟩
  calc
    (c*κ)*ρ^(3/2:ℝ) = c*(κ*ρ^(3/2:ℝ)) := by ring
    _ ≤ c*(κ*ρ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hκ.le) hc.le
    _ ≤ c*|v| := mul_le_mul_of_nonneg_left hlo hc.le
    _ ≤ (Φ w).re := hd

end Nuttall.DeficitI.ActualCentralLensGeometry

#print axioms Nuttall.DeficitI.ActualCentralLensGeometry.exists_uniform_actual_central_lens_geometry_clearance
