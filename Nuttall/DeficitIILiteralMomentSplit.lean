import Nuttall.DeficitIILiteralMoments
import Nuttall.DeficitIICorrectionMomentAnalytic
import Nuttall.DeficitIICorrectionContour
import Nuttall.DeficitIMellinPhysicalMomentRegularity
import Nuttall.DeficitIIFiniteFredholm

/-! Literal matrix split of Tempo §§2–4.
The vertical splitting is proved on the old guarded line.
The two contour transports are independent inputs:
F may move left, FJ must stay in the Dirichlet convergence domain. -/

namespace Nuttall.DeficitII

open Polynomial MeasureTheory
open Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Polynomial BigOperators

noncomputable section

/-- First-mode functional on the actual geometric D7 source.
Its integrability receipts are stated for the original
unnormalized density. -/
def tempoFirstModeGeometryFunctional
    (q : ℕ) (d ε a b : ℝ)
    (χ χ' : ℝ → ℝ)
    (hF : ∀ j : ℕ, Integrable
      (physicalMomentDensity a b χ χ' (X^j)
        (firstModeWeight q d ε))) :
    CDFunctional :=
  tempoContourFunctional (physicalMomentPoint a b χ)
    (physicalMomentTangent b χ')
    (firstModeWeight q d ε)
    (fun j => tempo_physical_monomial_integrable a b χ χ'
      (firstModeWeight q d ε) j (hF j))

theorem tempo_firstModeGeometry_cdMoment
    (q p : ℕ) (d ε a b : ℝ)
    (χ χ' : ℝ → ℝ)
    (hF : ∀ j : ℕ, Integrable
      (physicalMomentDensity a b χ χ' (X^j)
        (firstModeWeight q d ε))) :
    cdMoment
      (tempoFirstModeGeometryFunctional q d ε a b χ χ' hF) p =
      Matrix.of (fun i j : Fin p =>
        (∫ y : ℝ, physicalMomentDensity a b χ χ'
          (X^(i.val+j.val))
          (firstModeWeight q d ε) y) / tempoContourDen) := by
  ext i j
  exact tempo_contourFunctional_eq_physicalDensity a b χ χ'
    (firstModeWeight q d ε) _ (X^(i.val+j.val))

/-- The actual perturbation weight,
not a second copy of the full weight. -/
def tempoB9Weight (q : ℕ) (d ε : ℝ) (w : ℂ) : ℂ :=
  firstModeWeight q d ε w * dirichletTail d w

def tempoB9Moment
    (q j : ℕ) (d ε : ℝ) (γ τ : ℝ → ℂ) : ℂ :=
  ∫ y : ℝ,
    correctionMomentIntegrand q j d ε (γ y) *
      τ y / tempoContourDen

theorem tempo_b9Moment_eq_contour
    (q j : ℕ) (d ε : ℝ) (γ τ : ℝ → ℂ) :
    tempoB9Moment q j d ε γ τ =
      tempoContourMoment γ τ (tempoB9Weight q d ε) j := by
  unfold tempoB9Moment tempoContourMoment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    simp only [tempoB9Weight, correctionMomentIntegrand,
      tempoContourDensity, div_eq_mul_inv]
    ring)

def tempoB9Matrix
    (q p : ℕ) (d ε : ℝ) (γ τ : ℝ → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of (fun i j =>
    tempoB9Moment q (i.val+j.val) d ε γ τ)

/-- The literal matrix on B9's clipped graph.
The derivative here is the height derivative;
the proof that it is the tangent a.e. belongs to B9. -/
def tempoB9GraphMatrix
    (q p : ℕ) (d ε b xstar : ℝ) (χ : ℝ → ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  tempoB9Matrix q p d ε
    (correctionPoint b xstar ε χ)
    (fun y =>
      ((deriv (correctionX b xstar ε χ) y : ℝ) : ℂ) +
        Complex.I)

theorem tempo_full_integrand_split
    {q j : ℕ} {d ε : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    w^j * physicalMellinExpWeight q d ε w =
      w^j * firstModeWeight q d ε w +
        correctionMomentIntegrand q j d ε w := by
  rw [physicalMellinExpWeight,
    fullWeight_eq_firstMode_mul hd hw,
    correctionMomentIntegrand]
  ring

/-- B9a's domination and analyticity, plus I's full Mellin L¹ estimate,
prove absolute integrability of both literal pieces on the old line. -/
theorem tempo_vertical_monomials_integrable
    {q : ℕ} (hq : 0 < q)
    (t a : ℝ) (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*a →
      (∀ j : ℕ, Integrable (fun y : ℝ =>
        (cartPoint a y)^j *
          firstModeWeight q d ε (cartPoint a y))) ∧
      (∀ j : ℕ, Integrable (fun y : ℝ =>
        correctionMomentIntegrand q j d ε (cartPoint a y))) := by
  intro ε d hA

  have hε : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity

  have hw (y : ℝ) : 128 ≤ d*(cartPoint a y).re := by
    simpa only [cartPoint_re] using hA

  have hFull (j : ℕ) :
      Integrable (fun y : ℝ =>
        (cartPoint a y)^j *
          physicalMellinExpWeight q d ε (cartPoint a y)) :=
    physical_mellin_straight_monomial_integrable
      hq j t a hX hA

  have hCorr (j : ℕ) :
      Integrable (fun y : ℝ =>
        correctionMomentIntegrand q j d ε (cartPoint a y)) := by

    have hc : Continuous (fun y : ℝ =>
        correctionMomentIntegrand q j d ε (cartPoint a y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hy : (cartPoint a y) ∈ {w : ℂ | 1 < d*w.re} := by
        change 1 < d*(cartPoint a y).re
        linarith only [hw y]
      exact
        ((correctionMoment_analyticOnNhd hd q j ε _ hy).continuousAt).comp
          (vertical_hasDerivAt a y).continuousAt

    refine (hFull j).norm.mono' hc.aestronglyMeasurable ?_

    exact Filter.Eventually.of_forall (fun y => by
      have H :=
        correctionMoment_norm_le_full
          (w := cartPoint a y) hq t j hX (hw y)
      have he : scaledMellinWeight q t d (cartPoint a y) =
          physicalMellinExpWeight q d ε (cartPoint a y) :=
        scaledMellinWeight_eq_physical_exp hq t hX (hw y)
      change
        ‖correctionMomentIntegrand q j d ε (cartPoint a y)‖ ≤
          ‖(cartPoint a y)^j *
            scaledMellinWeight q t d (cartPoint a y)‖ at H
      rw [he] at H
      exact H)

  refine ⟨?_, hCorr⟩
  intro j
  refine ((hFull j).sub' (hCorr j)).congr ?_
  exact Filter.Eventually.of_forall (fun y => by
    change (cartPoint a y)^j * physicalMellinExpWeight q d ε (cartPoint a y) -
      correctionMomentIntegrand q j d ε (cartPoint a y) =
      (cartPoint a y)^j * firstModeWeight q d ε (cartPoint a y)
    rw [tempo_full_integrand_split (q := q) (j := j) (ε := ε) hd (hw y)]
    ring)

/-- Exact splitting of every normalized moment
(not the determinant yet). -/
theorem tempo_vertical_moment_split
    {q : ℕ} (hq : 0 < q)
    (t a : ℝ) (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*a → ∀ j : ℕ,
      physicalVerticalMellinMoment q j a d ε =
        normalizedStraightMoment (firstModeWeight q d ε) a j +
          tempoB9Moment q j d ε
            (cartPoint a) (fun _ => Complex.I) := by
  intro ε d hA j

  have hε : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := by dsimp [d]; positivity

  obtain ⟨hF,hJ⟩ :=
    tempo_vertical_monomials_integrable hq t a hX hA

  have hsplit (y : ℝ) :
      (cartPoint a y)^j *
        physicalMellinExpWeight q d ε (cartPoint a y) =
        (cartPoint a y)^j *
          firstModeWeight q d ε (cartPoint a y) +
        correctionMomentIntegrand q j d ε (cartPoint a y) :=
    tempo_full_integrand_split hd
      (by simpa only [cartPoint_re] using hA)

  rw [physicalVerticalMellinMoment_eq_normalizedStraightMoment,
    tempo_b9Moment_eq_contour,
    tempo_contourMoment_vertical]
  unfold normalizedStraightMoment
  simp_rw [hsplit]
  rw [integral_add (hF j) (hJ j), smul_add]
  simp only [tempoB9Weight, correctionMomentIntegrand, d, ε, mul_assoc]

/-- The matrix splitting on the original common vertical line. -/
theorem tempo_vertical_matrix_split
    {q : ℕ} (hq : 0 < q)
    (p : ℕ) (t a : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*a →
      (Matrix.of fun i j : Fin p =>
        physicalVerticalMellinMoment q
          (i.val+j.val) a d ε) =
        (Matrix.of fun i j : Fin p =>
          normalizedStraightMoment (firstModeWeight q d ε)
            a (i.val+j.val)) +
        tempoB9Matrix q p d ε
          (cartPoint a) (fun _ => Complex.I) := by
  intro ε d hA
  ext i j
  exact tempo_vertical_moment_split
    hq t a hX hA (i.val+j.val)

/-- No invertibility is used in this matrix equality.
Only moment transport, at exactly the finitely many
necessary indices, is required. -/
theorem tempo_full_vertical_eq_geometry_add_B9
    {q : ℕ} (hq : 0 < q)
    (p : ℕ) (t a : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    (γF τF γJ τJ : ℝ → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*a →
    ∀ (hFint : ∀ j : ℕ, Integrable
      (fun y : ℝ => (γF y)^j *
        tempoContourDensity γF τF
          (firstModeWeight q d ε) y)),
    (∀ j : ℕ, j ≤ 2*(p-1) →
      tempoContourMoment γF τF (firstModeWeight q d ε) j =
        normalizedStraightMoment (firstModeWeight q d ε) a j) →
    (∀ j : ℕ, j ≤ 2*(p-1) →
      tempoB9Moment q j d ε γJ τJ =
        tempoB9Moment q j d ε
          (cartPoint a) (fun _ => Complex.I)) →
      (Matrix.of fun i j : Fin p =>
        physicalVerticalMellinMoment q
          (i.val+j.val) a d ε) =
        cdMoment
          (tempoContourFunctional γF τF
            (firstModeWeight q d ε) hFint) p +
          tempoB9Matrix q p d ε γJ τJ := by

  intro ε d hA hFint hFmove hJmove
  rw [tempo_cdMoment_eq_contour]
  ext i j

  have hij : i.val+j.val ≤ 2*(p-1) := by
    have := i.isLt
    have := j.isLt
    omega

  change
    physicalVerticalMellinMoment q (i.val+j.val) a d ε =
      tempoContourMoment γF τF (firstModeWeight q d ε)
        (i.val+j.val) +
      tempoB9Moment q (i.val+j.val) d ε γJ τJ

  rw [hFmove _ hij, hJmove _ hij]
  exact tempo_vertical_moment_split
    hq t a hX hA (i.val+j.val)

/-- Literal C3/C4 matrix of the B9 correction,
with the oriented complex Jacobian in its scalar density. -/
theorem tempo_B9Matrix_eq_c3
    (q p : ℕ) (d ε : ℝ) (γ τ : ℝ → ℂ) :
    tempoB9Matrix q p d ε γ τ =
      c3MomentMatrix volume
        (c4Weighted
          (tempoContourDensity γ τ (tempoB9Weight q d ε))
          (fun (i : Fin p) (y : ℝ) => (γ y)^i.val))
        (fun (j : Fin p) (y : ℝ) => (γ y)^j.val) := by
  ext i j

  change tempoB9Moment q (i.val+j.val) d ε γ τ =
    ∫ y : ℝ,
      (tempoContourDensity γ τ (tempoB9Weight q d ε) y *
        (γ y)^i.val) * (γ y)^j.val

  rw [tempo_b9Moment_eq_contour, tempoContourMoment]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by
    dsimp only
    rw [pow_add]
    ring)

/-- C4 for the literal correction.
Nonvanishing is only a premise of this ratio,
never a consequence of the preceding splitting. -/
theorem tempo_B9_ratio
    (ℓ : CDFunctional) (q p : ℕ) (d ε : ℝ)
    (γ τ : ℝ → ℂ)
    (hM : (cdMoment ℓ p).det ≠ 0)
    (hJ : ∀ j : ℕ, j ≤ 2*(p-1) →
      Integrable (fun y : ℝ =>
        (γ y)^j *
          tempoContourDensity γ τ (tempoB9Weight q d ε) y)) :
    let v (i : Fin p) (y : ℝ) := (γ y)^i.val
    let ρ := tempoContourDensity γ τ (tempoB9Weight q d ε)
    ((cdMoment ℓ p) + tempoB9Matrix q p d ε γ τ).det /
      (cdMoment ℓ p).det =
      ∑ k ∈ Finset.range (p+1),
        (∫ x : Fin k → ℝ,
          (c4KernelMatrix v
            (c4Contract (cdMoment ℓ p)⁻¹ v) x).det *
            (∏ j, ρ (x j))
            ∂Measure.pi (fun _ : Fin k => volume)) /
          (k.factorial : ℂ) := by

  intro v ρ

  have hint (i j : Fin p) :
      Integrable (fun y : ℝ => (ρ y*v i y)*v j y) := by
    have hij : i.val+j.val ≤ 2*(p-1) := by
      have := i.isLt
      have := j.isLt
      omega
    refine (hJ _ hij).congr ?_
    exact Filter.Eventually.of_forall (fun y => by
      change (γ y)^(i.val+j.val)*ρ y =
        (ρ y*(γ y)^i.val)*(γ y)^j.val
      rw [pow_add]
      ring)

  rw [tempo_B9Matrix_eq_c3]
  exact c4_ratio_weighted
    volume (cdMoment ℓ p) hM v v ρ hint

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_firstModeGeometry_cdMoment
#print axioms Nuttall.DeficitII.tempo_vertical_monomials_integrable
#print axioms Nuttall.DeficitII.tempo_vertical_moment_split
#print axioms Nuttall.DeficitII.tempo_vertical_matrix_split
#print axioms Nuttall.DeficitII.tempo_full_vertical_eq_geometry_add_B9
#print axioms Nuttall.DeficitII.tempo_B9Matrix_eq_c3
#print axioms Nuttall.DeficitII.tempo_B9_ratio
