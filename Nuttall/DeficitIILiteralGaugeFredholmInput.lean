import Nuttall.DeficitIILiteralGaugedMoments
import Nuttall.DeficitIILiteralDeterminantBudget
import Nuttall.DeficitIICDGaugeFredholm
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology BigOperators Matrix

noncomputable section

set_option autoImplicit false

/-- The actual weighted A67 moment matrix
    is precisely the original B9 correction.

    No determinant nonvanishing is needed. -/
theorem a68_gauged_moment_matrix
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ) :

    let w := c18W S.a S.b z

    let γ :=
      correctionPoint S.b w.re e χ

    let τ : ℝ → ℂ :=
      fun y =>
        ((deriv
          (correctionX S.b w.re e χ)
          y : ℝ) : ℂ)+I

    let G :=
      c18LiteralG
        S.a S.b S.u S.h S.R lam e χ

    let ell :=
      calibratedMellinLevel
        S.a S.u S.h S.R lam e

    let ν :=
      a51CentralDensity S q χ w

    let F :=
      a67GaugeFamily S q p χ z

    tempoB9Matrix q p (4*(q:ℝ)*e) e γ τ =

      c3MomentMatrix volume
        (c4Weighted ν F) F := by

  intro w γ τ G ell ν F

  rw [tempo_B9Matrix_eq_c3]

  ext i j

  change
    (∫ y : ℝ,
      (tempoContourDensity γ τ
        (tempoB9Weight q (4*(q:ℝ)*e) e) y *
          (γ y)^i.val)*(γ y)^j.val) =

    ∫ y : ℝ, (ν y*F i y)*F j y

  apply integral_congr_ae

  exact Filter.Eventually.of_forall
    (fun y => by

      have hGauge :
          tempoContourDensity γ τ
            (tempoB9Weight q
              (4*(q:ℝ)*e) e) y =

            (tempoPhaseScalar q G ell
              (γ y))^2*ν y :=

        tempo_phase_density_eq
          q (4*(q:ℝ)*e) e G ell γ τ y

      change tempoContourDensity γ τ (tempoB9Weight q (4*(q:ℝ)*e) e) y *
        (γ y)^i.val * (γ y)^j.val = ν y * F i y * F j y
      rw [hGauge]

      change

        ((tempoPhaseScalar q G ell
            (γ y))^2*ν y*(γ y)^i.val)*
              (γ y)^j.val =

        (ν y*
          (tempoPhaseScalar q G ell
            (γ y)*(γ y)^i.val))*

          (tempoPhaseScalar q G ell
            (γ y)*(γ y)^j.val)

      ring)

/-- Exact literal input to C52.

    The base matrix, correction matrix,
    gauge family and density refer to the
    SAME physical contour.

    Existing CD handles both off-diagonal
    and diagonal kernel values.

    No signed remainder estimate is used. -/
theorem a68_literal_c52_input
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q n : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)
    (x₀ : ℝ)
    (ℓ : CDFunctional)
    (U : ℂ → Fin 2 → ℂ)

    -- Only denominator nonvanishing.
    (h0 :
      (firstModeMomentMatrix
        q n (4*(q:ℝ)*e) e x₀).det ≠ 0)

    (h1 :
      (firstModeMomentMatrix
        q (n+1) (4*(q:ℝ)*e) e x₀).det ≠ 0) :

    let w := c18W S.a S.b z

    let γ :=
      correctionPoint S.b w.re e χ

    let τ : ℝ → ℂ :=
      fun y =>
        ((deriv
          (correctionX S.b w.re e χ)
          y : ℝ) : ℂ)+I

    let G :=
      c18LiteralG
        S.a S.b S.u S.h S.R lam e χ

    let ell :=
      calibratedMellinLevel
        S.a S.u S.h S.R lam e

    let σ := tempoPhaseScalar q G ell

    let ν :=
      a51CentralDensity S q χ w

    let F :=
      a67GaugeFamily S q (n+1) χ z

    let A :=
      firstModeMomentMatrix
        q (n+1) (4*(q:ℝ)*e) e x₀

    -- The existing literal matrix receipt.
    TempoLiteralMatrixReceipt
      q (4*(q:ℝ)*e) e x₀ ℓ γ τ →

    -- Same analytic inputs as A11.
    (∀ y : ℝ,
      DifferentiableAt ℂ G (γ y)) →

    (∀ y : ℝ,
      U =ᶠ[𝓝 (γ y)]
        cdGaugeY ℓ n
          (cdTempoLeftGauge
            ((q:ℂ)*ell/2)) σ) →

    let Full :=
      Matrix.of
        (fun i j : Fin (n+1) =>
          physicalVerticalMellinMoment
            q (i.val+j.val)
            x₀ (4*(q:ℝ)*e) e)

    Full =
      A+c3MomentMatrix volume
        (c4Weighted ν F) F ∧

    Full.det/A.det =
      (A+c3MomentMatrix volume
        (c4Weighted ν F) F).det/A.det ∧

    (∀ x y : ℝ,

      c4Kernel F
        (c4Contract A⁻¹ F) x y =

          cdColumnKernel U
            (γ x) (γ y)) := by

  intro w γ τ G ell σ ν F A
    H hG hU Full

  have hBase :
      cdMoment ℓ (n+1) = A :=
    H.base_eq (n+1)

  have h0' : (cdMoment ℓ n).det ≠ 0 := by
    rw [H.base_eq n]
    exact h0

  have h1' :
      (cdMoment ℓ (n+1)).det ≠ 0 := by
    rw [hBase]
    exact h1

  -- Actual C52 perturbation matrix.

  have hCorr :
      tempoB9Matrix
        q (n+1) (4*(q:ℝ)*e) e γ τ =

      c3MomentMatrix volume
        (c4Weighted ν F) F :=

    a68_gauged_moment_matrix
      S q (n+1) χ z

  have hFull :
      Full =
        A+c3MomentMatrix volume
          (c4Weighted ν F) F := by

    rw [← hCorr,← hBase]

    exact H.full_eq (n+1)

  refine ⟨hFull,?_,?_⟩

  · rw [hFull]

  -- Factor the actual A67 gauge
  -- out of the finite-rank contraction.

  let v := cdPowerFamily (n+1) γ

  let P := (cdMoment ℓ (n+1))⁻¹

  have hF (i : Fin (n+1)) (y : ℝ) :
      F i y = σ (γ y)*v i y :=
    rfl

  have hContract
      (i : Fin (n+1)) (y : ℝ) :

      c4Contract P F i y =

        σ (γ y)*c4Contract P v i y := by

    simp only [
      c4Contract,hF,Finset.mul_sum]

    apply Finset.sum_congr rfl

    intro j hj

    ring

  have hFactor (x y : ℝ) :

      c4Kernel F
        (c4Contract P F) x y =

        σ (γ x)*σ (γ y)*
          c4Kernel v
            (c4Contract P v) x y := by

    simp only [
      c4Kernel,hF,hContract,
      Finset.mul_sum]

    apply Finset.sum_congr rfl

    intro i hi

    ring

  -- Existing scalar analyticity.
  -- Needed by CD only on collisions.

  have hσ (y : ℝ) :
      DifferentiableAt ℂ σ (γ y) := by

    change DifferentiableAt ℂ
      (fun ζ : ℂ =>
        Complex.exp
          (-(q:ℂ)*(G ζ-ell/2)))
      (γ y)

    exact
      (((hG y).sub_const
        (ell/2)).const_mul
          (-(q:ℂ))).cexp

  intro x y

  calc

    c4Kernel F
      (c4Contract A⁻¹ F) x y =

      c4Kernel F
        (c4Contract P F) x y := by

      unfold P
      rw [hBase]

    _ = σ (γ x)*σ (γ y)*
          c4Kernel v
            (c4Contract P v) x y :=
      hFactor x y

    _ = σ (γ x)*σ (γ y)*
          cdKernel ℓ (n+1)
            (γ x) (γ y) := by

      have Hcd :=
        cd_c4Kernel_eq
          ℓ (n+1) γ x y

      change
        c4Kernel v
          (c4Contract P v) x y =
            cdKernel ℓ (n+1)
              (γ x) (γ y) at Hcd

      rw [Hcd]

    _ = cdColumnKernel
          (cdGaugeY ℓ n
            (cdTempoLeftGauge
              ((q:ℂ)*ell/2)) σ)
          (γ x) (γ y) :=

      (cd_gauge_kernel_eq
        ℓ n h0' h1'
        (cdTempoLeftGauge
          ((q:ℂ)*ell/2))
        (cd_tempo_leftGauge_det
          ((q:ℂ)*ell/2))
        σ (γ x) (γ y)
        (fun _ => hσ x)).symm

    _ = cdColumnKernel U
          (γ x) (γ y) :=

      (cd_columnKernel_congr
        (hU x) (hU y)).symm

end
end Nuttall.DeficitII
