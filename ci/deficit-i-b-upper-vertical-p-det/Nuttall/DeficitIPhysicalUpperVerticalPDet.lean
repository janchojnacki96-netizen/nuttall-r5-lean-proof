import Nuttall.DeficitIAiryPhysicalTipInverse
import Nuttall.DeficitISzegoInfinity
import Nuttall.DeficitIOuterModel
import Nuttall.DeficitICurvedQuarterRoot
import Nuttall.DeficitIOuterLog

/-! Nonsingularity of the exact unshifted upper local P value:
the Szegő factors are exponentials, the actual curved Γ never
vanishes, and the selected Airy sector has determinant one. -/
namespace Nuttall.DeficitI
open Complex
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.OuterModel Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Matrix
noncomputable section

theorem physical_upper_vertical_unshifted_P_det_ne_zero
    {a b d : ℝ} {χ χ' : ℝ → ℝ} {w ζ : ℂ} (hζ : ζ ≠ 0) :
    let Glog := weightLog d w
    let Fplus := Matrix.diagonal (![Complex.exp (Glog/2),
      Complex.exp (-(Glog/2))]:Fin 2 → ℂ)
    let Fminus := Matrix.diagonal (![Complex.exp (-(Glog/2)),
      Complex.exp (Glog/2)]:Fin 2 → ℂ)
    let N := outerModel (szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ w) (szegoFunction a b χ χ' (weightLog d) w)
    (N*Fplus*d7B0Inverse ζ ζ.arg*physicalAiryMatrix ζ .lowerRight*
      d7RightInverse ζ ζ.arg*Fminus).det ≠ 0 := by
  intro Glog Fplus Fminus N
  have hN : N.det=1 :=
    outerModel_det _ _ _ (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _) (Complex.exp_ne_zero _)
  have hFplus : Fplus.det ≠ 0 := by
    change (Matrix.diagonal (![Complex.exp (Glog/2),
      Complex.exp (-(Glog/2))]:Fin 2 → ℂ)).det ≠ 0
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hFminus : Fminus.det ≠ 0 := by
    change (Matrix.diagonal (![Complex.exp (-(Glog/2)),
      Complex.exp (Glog/2)]:Fin 2 → ℂ)).det ≠ 0
    rw [Matrix.det_diagonal,Fin.prod_univ_two]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hb0 := (Matrix.isUnit_iff_isUnit_det
    (↑((d7B0Unit ζ ζ.arg hζ)⁻¹) : Mat)).mp (((d7B0Unit ζ ζ.arg hζ)⁻¹).isUnit)
  have hb' : (d7B0Inverse ζ ζ.arg).det ≠ 0 := by
    simpa only [d7B0Unit_inv] using hb0.ne_zero
  have hr0 := (Matrix.isUnit_iff_isUnit_det
    (↑((d7RightUnit ζ ζ.arg)⁻¹) : Mat)).mp (((d7RightUnit ζ ζ.arg)⁻¹).isUnit)
  have hr' : (d7RightInverse ζ ζ.arg).det ≠ 0 := by
    simpa only [d7RightUnit_inv] using hr0.ne_zero
  simp only [Matrix.det_mul,hN,one_mul,physicalAiryMatrix_det,mul_one]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hFplus hb') hr') hFminus

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_unshifted_P_det_ne_zero
