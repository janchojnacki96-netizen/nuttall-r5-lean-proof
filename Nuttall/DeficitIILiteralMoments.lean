import Nuttall.DeficitIIMomentNorm
import Nuttall.DeficitIPhysicalMomentContour
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Literal bilinear moments on an oriented real parametrization.
No nonsingularity or contour deformation is assumed by the construction. -/
namespace Nuttall.DeficitII

open Polynomial MeasureTheory
open Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Polynomial

noncomputable section

/-- The factor 2πi is included exactly once. -/
def tempoContourDen : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

def tempoContourDensity (γ τ : ℝ → ℂ) (H : ℂ → ℂ)
    (y : ℝ) : ℂ :=
  τ y * H (γ y) / tempoContourDen

def tempoContourMoment (γ τ : ℝ → ℂ) (H : ℂ → ℂ)
    (j : ℕ) : ℂ :=
  ∫ y : ℝ, (γ y)^j * tempoContourDensity γ τ H y

private theorem tempo_integrable_eval (γ ρ : ℝ → ℂ)
    (hm : ∀ j : ℕ, Integrable
      (fun y : ℝ => (γ y)^j * ρ y))
    (P : ℂ[X]) :
    Integrable (fun y : ℝ => P.eval (γ y) * ρ y) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      have heq : (fun y : ℝ => (P+Q).eval (γ y) * ρ y) =
          (fun y : ℝ => P.eval (γ y) * ρ y) +
          (fun y : ℝ => Q.eval (γ y) * ρ y) := by
        funext y
        simp only [Polynomial.eval_add, add_mul, Pi.add_apply]
      rw [heq]
      exact hP.add hQ
  | monomial j c =>
      simpa only [Polynomial.eval_monomial, mul_assoc]
        using (hm j).const_mul c

/-- A genuine complex-linear map, not the Bochner integral of an
arbitrary nonintegrable function. Monomial integrability gives the full domain. -/
def tempoMomentFunctional (γ ρ : ℝ → ℂ)
    (hm : ∀ j : ℕ, Integrable
      (fun y : ℝ => (γ y)^j * ρ y)) :
    CDFunctional where
  toFun P := ∫ y : ℝ, P.eval (γ y) * ρ y
  map_add' P Q := by
    change (∫ y : ℝ, (P+Q).eval (γ y)*ρ y) =
      (∫ y : ℝ, P.eval (γ y)*ρ y) +
      (∫ y : ℝ, Q.eval (γ y)*ρ y)
    simp only [Polynomial.eval_add, add_mul]
    exact integral_add
      (tempo_integrable_eval γ ρ hm P)
      (tempo_integrable_eval γ ρ hm Q)
  map_smul' c P := by
    change (∫ y : ℝ, (c • P).eval (γ y)*ρ y) =
      c • (∫ y : ℝ, P.eval (γ y)*ρ y)
    simp only [Polynomial.eval_smul, smul_eq_mul,
      mul_assoc, integral_const_mul]

def tempoContourFunctional
    (γ τ : ℝ → ℂ) (H : ℂ → ℂ)
    (hm : ∀ j : ℕ, Integrable
      (fun y : ℝ =>
        (γ y)^j * tempoContourDensity γ τ H y)) :
    CDFunctional :=
  tempoMomentFunctional γ
    (tempoContourDensity γ τ H) hm

theorem tempo_contourFunctional_monomial
    (γ τ : ℝ → ℂ) (H : ℂ → ℂ)
    (hm : ∀ j : ℕ, Integrable
      (fun y : ℝ =>
        (γ y)^j * tempoContourDensity γ τ H y))
    (j : ℕ) :
    tempoContourFunctional γ τ H hm (X^j) =
      tempoContourMoment γ τ H j := by
  change (∫ y : ℝ, (X^j : ℂ[X]).eval (γ y) *
    tempoContourDensity γ τ H y) = _
  simp only [Polynomial.eval_X_pow, tempoContourMoment]

/-- Literally i+j, with no transpose, shift,
conjugation or extra scale. -/
theorem tempo_cdMoment_eq_contour
    (γ τ : ℝ → ℂ) (H : ℂ → ℂ)
    (hm : ∀ j : ℕ, Integrable
      (fun y : ℝ =>
        (γ y)^j * tempoContourDensity γ τ H y))
    (p : ℕ) :
    cdMoment (tempoContourFunctional γ τ H hm) p =
      Matrix.of (fun i j : Fin p =>
        tempoContourMoment γ τ H (i.val+j.val)) := by
  ext i j
  exact tempo_contourFunctional_monomial γ τ H hm
    (i.val+j.val)

/-- The actual D7 source and its oriented tangent,
including the two tails. -/
theorem tempo_contourFunctional_eq_physicalDensity
    (a b : ℝ) (χ χ' : ℝ → ℝ) (H : ℂ → ℂ)
    (hm : ∀ j : ℕ, Integrable (fun y : ℝ =>
      (physicalMomentPoint a b χ y)^j *
        tempoContourDensity (physicalMomentPoint a b χ)
          (physicalMomentTangent b χ') H y))
    (P : ℂ[X]) :
    tempoContourFunctional (physicalMomentPoint a b χ)
      (physicalMomentTangent b χ') H hm P =
      (∫ y : ℝ, physicalMomentDensity a b χ χ' P H y) /
        tempoContourDen := by
  change (∫ y : ℝ, P.eval (physicalMomentPoint a b χ y) *
    tempoContourDensity (physicalMomentPoint a b χ)
      (physicalMomentTangent b χ') H y) = _
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    simp only [tempoContourDensity, physicalMomentDensity,
      div_eq_mul_inv]
    ring)

/-- On an upward vertical line dw=i dy;
no imaginary factor remains. -/
theorem tempo_vertical_density
    (a : ℝ) (H : ℂ → ℂ) (y : ℝ) :
    tempoContourDensity (cartPoint a)
      (fun _ => Complex.I) H y =
      ((1/(2*Real.pi) : ℝ) : ℂ) *
        H (cartPoint a y) := by
  have hπ : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi : Complex.I ≠ 0 := Complex.I_ne_zero
  unfold tempoContourDensity tempoContourDen
  push_cast <;> field_simp [hπ,hi] <;> ring

theorem tempo_contourMoment_vertical
    (a : ℝ) (H : ℂ → ℂ) (j : ℕ) :
    tempoContourMoment (cartPoint a)
      (fun _ => Complex.I) H j =
      normalizedStraightMoment H a j := by
  unfold tempoContourMoment normalizedStraightMoment
  simp_rw [tempo_vertical_density]
  change (∫ y : ℝ, (cartPoint a y)^j *
    (((1/(2*Real.pi) : ℝ) : ℂ) * H (cartPoint a y))) =
    ((1/(2*Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (cartPoint a y)^j * H (cartPoint a y))
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    change (cartPoint a y)^j *
      (((1/(2*Real.pi) : ℝ) : ℂ) * H (cartPoint a y)) =
      ((1/(2*Real.pi) : ℝ) : ℂ) *
        ((cartPoint a y)^j * H (cartPoint a y))
    ring)

/-- Normalization preserves absolute integrability
of the original source. -/
theorem tempo_physical_monomial_integrable
    (a b : ℝ) (χ χ' : ℝ → ℝ)
    (H : ℂ → ℂ) (j : ℕ)
    (hj : Integrable
      (physicalMomentDensity a b χ χ' (X^j) H)) :
    Integrable (fun y : ℝ =>
      (physicalMomentPoint a b χ y)^j *
        tempoContourDensity (physicalMomentPoint a b χ)
          (physicalMomentTangent b χ') H y) := by
  refine (hj.mul_const tempoContourDen⁻¹).congr ?_
  exact Filter.Eventually.of_forall (fun y => by
    simp only [physicalMomentDensity, Polynomial.eval_X_pow,
      tempoContourDensity, div_eq_mul_inv]
    ring)

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_cdMoment_eq_contour
#print axioms Nuttall.DeficitII.tempo_contourFunctional_eq_physicalDensity
#print axioms Nuttall.DeficitII.tempo_contourMoment_vertical
#print axioms Nuttall.DeficitII.tempo_physical_monomial_integrable
