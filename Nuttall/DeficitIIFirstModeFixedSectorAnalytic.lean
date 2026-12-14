import Nuttall.DeficitIIFirstModeAiryUnitsAnalytic
import Nuttall.DeficitIPhysicalUpperLowerRightPAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI Airy Airy.Saddle CurvedRoot SzegoLocalTubeBound
open Complex Set Filter
open scoped Matrix Topology
noncomputable section

private theorem analytic_fixed_sector_mul_entry {A B : ℂ → Mat} {w : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) w)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) w)
    (i j : Fin 2) : AnalyticAt ℂ (fun z => (A z*B z) i j) w := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

/-- The actual first-mode unshifted Airy parametrix on a fixed sector.
Its six factors are the literal outer, half-weight and Airy fields. -/
theorem firstMode_fixed_sector_parametrix_analyticAt
    {q a b d Xr L η B G : ℝ} {χ : ℝ → ℝ} {U V W : Set ℂ}
    {chart : ℂ → ℂ} {w : ℂ} (S : Sector)
    (hChart : AnalyticAt ℂ chart w)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hoff : w ∉ curvedCut b χ) (hd : 0 < d) (hw : w ∈ firstModeLogDomain d)
    (hSlit : ((q^(2/3:ℝ):ℝ):ℂ)*chart w ∈ slitPlane) :
    let ζ := fun z : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*chart z
    let P := fun z : ℂ => d7PhysicalParametrix (firstModeOuterUnit a b d χ z)
      (firstModeHalfWeightUnit d z) S (ζ z) (ζ z).arg
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => P z i j) w) ∧ IsUnit (P w) := by
  intro ζ P
  have hSlit' : ζ w ∈ slitPlane := hSlit
  have hζ : AnalyticAt ℂ ζ w := analyticAt_const.mul hChart
  have hB (i j : Fin 2) :
      AnalyticAt ℂ (fun z => d7B0Inverse (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal (w := ζ w) hSlit' i j).1.comp hζ
  have hT (i j : Fin 2) :
      AnalyticAt ℂ (fun z => d7RightInverse (ζ z) (ζ z).arg i j) w :=
    (physical_Airy_inverse_factors_analyticAt_principal (w := ζ w) hSlit' i j).2.comp hζ
  have hA (i j : Fin 2) :
      AnalyticAt ℂ (fun z => physicalAiryMatrix (ζ z) S i j) w :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt S (ζ w) i j).comp hζ
  have hF (i j : Fin 2) := (firstModeHalfWeightUnit_entries_analyticAt hd hw i j).1
  have hFi (i j : Fin 2) := (firstModeHalfWeightUnit_entries_analyticAt hd hw i j).2
  have hN (i j : Fin 2) := firstModeOuterUnit_value_analyticAt HS hoff i j
  refine ⟨?_, d8D7PhysicalParametrix_unit _ _ _ (slitPlane_ne_zero hSlit)⟩
  intro i j
  exact analytic_fixed_sector_mul_entry
    (analytic_fixed_sector_mul_entry (analytic_fixed_sector_mul_entry
      (analytic_fixed_sector_mul_entry (analytic_fixed_sector_mul_entry hN hF) hB) hA) hT)
    hFi i j

end
end Nuttall.DeficitII
