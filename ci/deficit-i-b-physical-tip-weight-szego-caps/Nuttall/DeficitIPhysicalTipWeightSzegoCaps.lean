import Nuttall.DeficitISzegoPhysicalTube

namespace Nuttall.DeficitI
open Complex Metric Set TruncatedDeformation OuterLog SzegoRegularizedTrace
open SzegoLocalTubeBound SzegoPhysicalTube PhysicalCutClearance CurvedRoot

/-- At either actual tip, any point of the local punctured disk off K
inherits all scalar Mellin and Szegő bounds from the same physical tube. -/
theorem actual_tip_weightLog_and_szego_caps
    {a b Xr L δ Kmax d ρ M P : ℝ} {χ χ' : ℝ → ℝ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M P (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hd : 0 < d) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L)
    (hP : 128 ≤ P) (hSmall : physicalCorrectionBudget P ≤ 1)
    {A w : ℂ} (hA : A ∈ curvedCut b χ) (hw : w ∈ ball A (M*ρ))
    (hOff : w ∉ curvedCut b χ) :
    ‖weightLog d w‖ ≤ physicalSzegoValueCap δ Kmax ∧
    ‖szegoFunction a b χ χ' (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
    ‖(szegoFunction a b χ χ' (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  have hTube : w ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ) < M*ρ
    exact lt_of_le_of_lt (infDist_le_dist_of_mem hA) (Metric.mem_ball.mp hw)
  obtain ⟨hRe,hLo,hHi⟩ := HT.tube_disk_pointwise w hTube w
    (mem_closedBall_self hρ)
  have hRe' : P ≤ d*w.re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hRe.le
  exact ⟨weightLog_norm_le_physical_tube hd hδ hP hRe' hSmall hLo hHi,
    szegoFunction_norm_and_inv_norm_le_in_tube HT HS hL hTube hOff⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_tip_weightLog_and_szego_caps
