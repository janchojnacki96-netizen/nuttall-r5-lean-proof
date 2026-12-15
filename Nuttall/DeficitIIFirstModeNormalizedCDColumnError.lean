import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Nuttall.DeficitIIFirstModeOuterSaddleCorrection
import Nuttall.DeficitIIKernelJetError

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterModel Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Matrix BigOperators
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Compare the normalized CD column to the actual Szegő outer
matrix using the same stopped matrix and exterior label. The upper
and lower nodes can use this independently; no separate CD normalization constant is divided out
of an error bound after the comparison. -/
theorem c90_actual_normalized_cd_column_error
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) (w : ℂ)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hDisk : ∀ tip, (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖)
    (hLabel : d8ActualStoppedOuterLensLabel stop.E stop.Q (e^8) stop.F χ w = none) :
    let H := c85StoppedCDMatrix stop q n S χ ℓ w
    let N := firstModeOuterValueB16 S.a S.b (4*(q:ℝ)*e) χ w
    let ell := calibratedMellinLevel S.a S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e
    let s := tempoPhaseScalar q
      (c18LiteralG S.a S.b S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e χ) ell
    let Y := cdGaugeY ℓ n (cdTempoLeftGauge ((q:ℂ)*ell/2)) s
    (∀ i j, ‖(H-1) i j‖ ≤ δ) →
    (∀ i, ‖N i 0‖ ≤ C) →
    ∀ i, ‖Y w i - N i 0‖ ≤ 2*δ*C := by
  intro H N ell s Y hH hN i
  let U : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
    (c81NormalizedCDRow q n S χ ℓ i w).ofLp j
  let Ni := firstModeOuterModelInv S.a S.b (4*(q:ℝ)*e) χ w
  have hc : H = U * Ni := c85_stopped_matrix_eq_outer stop q n S χ ℓ w hDisk hLabel
  have hInv : Ni*N=1 := by
    exact (outerModel_inverse
      (szegoInfinity S.a S.b χ (deriv χ) (firstModeLog (4*(q:ℝ)*e)))
      (curvedGamma S.a S.b χ w)
      (szegoFunction S.a S.b χ (deriv χ) (firstModeLog (4*(q:ℝ)*e)) w)
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)).2
  have hm : U-N=(H-1)*N := by
    rw [sub_mul,one_mul,hc,mul_assoc,hInv,mul_one]
  have hEq : U i 0 = Y w i :=
    congrFun (c81_normalized_first_column_eq q n S χ ℓ w) i
  rw [← hEq]
  change ‖(U-N) i 0‖ ≤ _
  rw [hm,Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ ≤ ‖(H-1) i 0*N 0 0‖ + ‖(H-1) i 1*N 1 0‖ := norm_add_le _ _
    _ ≤ δ*C+δ*C := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (hH i 0) (hN 0) (norm_nonneg _) hδ)
        (mul_le_mul (hH i 1) (hN 1) (norm_nonneg _) hδ)
    _ = _ := by ring

end
end Nuttall.DeficitII
