import Nuttall.DeficitIIFirstModeSector
import Nuttall.DeficitIINativeD9Budget
import Nuttall.DeficitID10ActualExteriorContradiction
import Nuttall.DeficitIPhysicalMomentContour
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.CurvedQuarterRoot
open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

/-- Actual first-mode polynomial prefactor
    on the signed Stirling sector. -/
theorem firstMode_prefactor_polynomial_sector
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hsector : -‖w‖/2 ≤ w.re)
    (hlarge : 144 ≤ d*‖w‖) :
    ‖firstModePrefactor d w‖ ≤
      3*(1+‖w‖)^2 := by

  obtain ⟨_,hA,hG⟩ :=
    firstMode_sector_factor_data
      hd hsector hlarge

  have H (z : ℂ)
      (hz : ‖z-1‖ ≤ 1/2) :
      ‖z‖ ≤ 3/2 := by

    have H' := norm_add_le (z-1) (1:ℂ)

    rw [sub_add_cancel,norm_one] at H'

    linarith only [H',hz]

  have hw₁ : 1 ≤ 1+‖w‖ := by
    linarith only [norm_nonneg w]

  have hPow :
      ‖w‖^(7/4:ℝ) ≤ (1+‖w‖)^2 := by

    calc
      _ ≤ (1+‖w‖)^(7/4:ℝ) :=
        Real.rpow_le_rpow
          (norm_nonneg _)
          (by linarith)
          (by norm_num)

      _ ≤ (1+‖w‖)^(2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          hw₁ (by norm_num)

      _ = _ := by rw [Real.rpow_two]

  unfold firstModePrefactor

  simp only [norm_mul]

  rw [show (7/4:ℂ) =
    ((7/4:ℝ):ℂ) by norm_num,
    Complex.norm_cpow_real]

  calc
    _ ≤ (1+‖w‖)^2*(3/2)*(3/2) :=
      mul_le_mul
        (mul_le_mul hPow (H _ hA)
          (norm_nonneg _) (sq_nonneg _))
        (H _ hG)
        (norm_nonneg _) (by positivity)

    _ ≤ _ := by
      nlinarith only [sq_nonneg (1+‖w‖)]

/-- The logarithmic representation of F on
    the sector contains no zeta factor. -/
theorem firstModeWeight_eq_exp_sector
    {q : ℕ} {d ε : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hsector : -‖w‖/2 ≤ w.re)
    (hlarge : 144 ≤ d*‖w‖) :
    firstModeWeight q d ε w =
      Complex.exp
        (firstModeLog d w -
          (q:ℂ)*physicalMellinPotential ε w) := by

  unfold firstModeWeight

  rw [← exp_firstModeLog
      (firstModeLogDomain_of_sector
        hd hsector hlarge),
      ← Complex.exp_add] <;>
    simp [sub_eq_add_neg]

/-- D_p[F] on the initial positive Mellin line. -/
def firstModeMomentMatrix
    (q p : ℕ) (d ε x₀ : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p =>
    normalizedStraightMoment
      (firstModeWeight q d ε)
      x₀ (i.val+j.val)

/-- Exact first-mode monomial density on the
    signed base contour, not Gamma of FJ. -/
def firstModeMonomialDensity
    (q j : ℕ) (a b d ε : ℝ)
    (χ : ℝ → ℝ) (y : ℝ) : ℂ :=
  let γ := physicalMomentPoint a b χ y
  γ^j *
    physicalMomentTangent b (deriv χ) y *
      firstModeWeight q d ε γ

/-- Literal replacement of the full-weight
    source density in D10. -/
def firstModeSourceDensity
    (q p : ℕ) (a b d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) :
    ℝ → ℂ :=
  physicalMomentDensity
    a b χ (deriv χ)
    (kernelPolynomial c)
    (firstModeWeight q d ε)

/-- Same homogeneous moments as D10,
    but for the literal first mode only. -/
def FirstModeLiteralMomentZero
    (q p : ℕ) (a b d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) : Prop :=
  ∀ j < p,
    let γ := physicalMomentPoint a b χ
    let g :=
      firstModeSourceDensity q p a b d ε χ c
    Integrable (fun y => (γ y)^j*g y) ∧
      (∫ y, (γ y)^j*g y)=0

/-- Singularity of the actual initial moment
    matrix produces the same nonzero coefficient
    on the signed base contour.

    The only contour input is exact transport
    of the literal F monomials. -/
theorem firstMode_literalMoments_of_det_zero
    {q p : ℕ} {a b d ε x₀ : ℝ}
    {χ : ℝ → ℝ}
    (hI : ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity
          q j a b d ε χ))
    (hTransport : ∀ j : ℕ,
      (∫ y, firstModeMonomialDensity
        q j a b d ε χ y) =
        (2*(Real.pi:ℂ)*I) *
          normalizedStraightMoment
            (firstModeWeight q d ε) x₀ j)
    (hdet :
      (firstModeMomentMatrix
        q p d ε x₀).det = 0) :
    ∃ c : Fin p → ℂ,
      c ≠ 0 ∧
        FirstModeLiteralMomentZero
          q p a b d ε χ c := by

  classical

  obtain ⟨c,hc,hker⟩ :=
    right_kernel_of_det_zero
      (firstModeMomentMatrix q p d ε x₀)
      hdet

  refine ⟨c,hc,?_⟩

  intro j hj γ g

  let m := fun k : ℕ =>
    firstModeMonomialDensity q k a b d ε χ

  have hK :
      ∑ k : Fin p,
        c k *
          normalizedStraightMoment
            (firstModeWeight q d ε)
            x₀ (j+k.val) = 0 := by

    simpa
      [firstModeMomentMatrix,
       Matrix.mulVec_apply_eq_sum,mul_comm]
      using congrFun hker (⟨j,hj⟩ : Fin p)

  have hEq :
      (fun y => (γ y)^j*g y) =
        fun y =>
          ∑ k : Fin p, c k*m (j+k.val) y := by

    funext y

    dsimp only
      [γ,g,firstModeSourceDensity,
       physicalMomentDensity,m,
       firstModeMonomialDensity]

    rw [kernelPolynomial_eval]

    simp only [Finset.mul_sum,Finset.sum_mul]

    apply Finset.sum_congr rfl

    intro k _

    rw [pow_add]

    ring

  have hIk (k : Fin p) :
      Integrable
        (fun y => c k*m (j+k.val) y) :=
    (hI (j+k.val)).const_mul (c k)

  rw [hEq]

  constructor

  · exact integrable_finsetSum _
      (fun k _ => hIk k)

  · rw [integral_finsetSum _
      (fun k _ => hIk k)]

    simp_rw [integral_const_mul]

    have hT (k : Fin p) :
        (∫ y, m (j+k.val) y) =
          (2*(Real.pi:ℂ)*I) *
            normalizedStraightMoment
              (firstModeWeight q d ε)
              x₀ (j+k.val) :=
      hTransport (j+k.val)

    simp_rw [hT]

    calc
      _ =
        (2*(Real.pi:ℂ)*I) *
          (∑ k : Fin p,
            c k *
              normalizedStraightMoment
                (firstModeWeight q d ε)
                x₀ (j+k.val)) := by

        rw [Finset.mul_sum]

        apply Finset.sum_congr rfl

        intro k _

        ring

      _ = 0 := by rw [hK,mul_zero]

/-- Actual Cauchy transform of the first-mode
    source, with the original D10 orientation. -/
def firstModeY₂
    (q p : ℕ) (a b d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (w : ℂ) : ℂ :=
  cauchyArcCauchyScale 1 *
    cauchySourceTransform volume
      (physicalMomentPoint a b χ)
      (firstModeSourceDensity q p a b d ε χ c)
      w

/-- The old phase normalization is unchanged.
    Only the literal second entry is replaced. -/
def firstModeNormalizedRow
    (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) : ℂ × ℂ :=
  let e :=
    physicalMellinOuterExponential
      a b u h R lam ε (q:ℝ) χ ell w
  ((kernelPolynomial c).eval w/e,
    firstModeY₂ q p a b d ε χ c w*e)

/-- The Szego model must use log f without zeta. -/
def firstModeOuterModelInv
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  outerModelInv
    (szegoInfinity
      a b χ (deriv χ) (firstModeLog d))
    (curvedGamma a b χ w)
    (szegoFunction
      a b χ (deriv χ) (firstModeLog d) w)

theorem firstModeOuterModelInv_det_ne_zero
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    (firstModeOuterModelInv a b d χ w).det
      ≠ 0 := by

  let Dinf :=
    szegoInfinity
      a b χ (deriv χ) (firstModeLog d)

  let γ := curvedGamma a b χ w

  let Dw :=
    szegoFunction
      a b χ (deriv χ) (firstModeLog d) w

  have hDinf : Dinf ≠ 0 :=
    szegoInfinity_ne_zero _ _ _ _ _

  have hγ : γ ≠ 0 :=
    curvedGamma_ne_zero _ _ _ _

  have hD : Dw ≠ 0 :=
    Complex.exp_ne_zero _

  have hInv :=
    (outerModel_inverse
      Dinf γ Dw hDinf hγ hD).2

  have hDet :=
    congrArg
      (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
      hInv

  rw [Matrix.det_mul,Matrix.det_one] at hDet

  intro hzero

  change (outerModelInv Dinf γ Dw).det = 0
    at hzero

  rw [hzero,zero_mul] at hDet

  exact zero_ne_one hDet

/-- Literal exterior branch of the new row. -/
def firstModeExteriorRow
    (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) : ℂ × ℂ :=
  let U :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell w
  let N := firstModeOuterModelInv a b d χ w
  (U.1*N 0 0+U.2*N 1 0,
    U.1*N 0 1+U.2*N 1 1)

/-- The final algebraic D10 step.
    No determinant of moments is used. -/
theorem firstModeExterior_zero_imp_polynomial_zero
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    {χ : ℝ → ℝ} {c : Fin p → ℂ}
    {ell w : ℂ}
    (hZero :
      firstModeExteriorRow
        q p a b u h R lam d ε χ c ell w
          = (0,0)) :
    (kernelPolynomial c).eval w = 0 := by

  let U :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell w

  let N := firstModeOuterModelInv a b d χ w

  have hN : N.det ≠ 0 :=
    firstModeOuterModelInv_det_ne_zero
      a b d χ w

  have h0 := congrArg Prod.fst hZero
  have h1 := congrArg Prod.snd hZero

  change U.1*N 0 0+U.2*N 1 0=0 at h0
  change U.1*N 0 1+U.2*N 1 1=0 at h1

  have hU : U.1*N.det = 0 := by

    calc
      _ =
        (U.1*N 0 0+U.2*N 1 0)*N 1 1 -
        (U.1*N 0 1+U.2*N 1 1)*N 1 0 := by

        rw [Matrix.det_fin_two]

        ring

      _ = 0 := by
        simp only [h0,h1,zero_mul,sub_zero]

  have hU0 :=
    (mul_eq_zero.mp hU).resolve_right hN

  change
    (kernelPolynomial c).eval w /
      physicalMellinOuterExponential
        a b u h R lam ε (q:ℝ) χ ell w = 0
    at hU0

  have hE :
      physicalMellinOuterExponential
        a b u h R lam ε (q:ℝ) χ ell w ≠ 0 :=
    Complex.exp_ne_zero _

  exact (div_eq_zero_iff.mp hU0).resolve_right hE

/-- Reuse the verified nonzero-polynomial
    contradiction on an eventual real tail. -/
theorem firstMode_false_of_d9_and_exterior
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    {χ : ℝ → ℝ} {c : Fin p → ℂ}
    {ell : ℂ} {Sasm : Set ℂ}
    {H : ℂ → D8Row}
    (hc : c ≠ 0)
    (hD9 : ∀ w ∉ Sasm, H w = 0)
    (hExterior :
      ∀ᶠ x : ℝ in atTop,
        let w := (x:ℂ)
        w ∉ Sasm ∧
          ((H w).ofLp 0,(H w).ofLp 1) =
            firstModeExteriorRow
              q p a b u h R lam d ε χ c ell w) :
    False := by

  obtain ⟨x,hx,hP⟩ :=
    (hExterior.and
      (d10_kernelPolynomial_eval_real_eventually_ne_zero
        hc)).exists

  change
    (x:ℂ) ∉ Sasm ∧
      ((H (x:ℂ)).ofLp 0,(H (x:ℂ)).ofLp 1) =
        firstModeExteriorRow
          q p a b u h R lam d ε χ c ell (x:ℂ)
    at hx

  have hZero :
      firstModeExteriorRow
        q p a b u h R lam d ε χ c ell (x:ℂ)
          = (0,0) :=
    hx.2.symm.trans
      (by simp [hD9 _ hx.1])

  exact hP
    (firstModeExterior_zero_imp_polynomial_zero
      hZero)

end
end Nuttall.DeficitII
