import Nuttall.DeficitIMellinActualNormalizedRow
import Nuttall.DeficitIPhysicalHomogeneousY
import Nuttall.DeficitIPhysicalYUSTipRow

/-! The C actual Mellin row and the B physical sector row are the
same literal Y,U,S. On the original source we equate the raw
scaled Mellin weight with the full physical exponential, with
no such substitution off the justified region. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.CurvedRoot
open scoped Matrix

noncomputable section

set_option autoImplicit false

/-- Pointwise equality of the full D1 source numerator on exactly
the actual cut-plus-rays parametrization. -/
theorem actualMellin_rawDensity_eq_physicalDensity
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b : ℝ} {χ : ℝ→ℝ} (c : Fin p→ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
    physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q t d)=
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight q d ε) := by
  intro ε d ha
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  funext y
  let w := physicalMomentPoint a b χ y
  have hr : a≤w.re := by
    unfold w physicalMomentPoint
    split_ifs with hy
    · simpa only [cartPoint_re] using hRight y hy
    · rw [cartPoint_re]
  have hw : 128≤d*w.re := ha.trans (mul_le_mul_of_nonneg_left hr hd.le)
  have hω : scaledMellinWeight q t d w=physicalMellinExpWeight q d ε w :=
    scaledMellinWeight_eq_physical_exp hq t hX hw
  change physicalMomentTangent b (deriv χ) y*(kernelPolynomial c).eval w*scaledMellinWeight q t d w =
    physicalMomentTangent b (deriv χ) y*(kernelPolynomial c).eval w*physicalMellinExpWeight q d ε w
  rw [hω]

/-- Same orientation and 1/(2πi), same coefficient polynomial,
same parametric density. This is an exact pointwise identity of
the two Y₂ definitions, not merely a boundary equality. -/
theorem actualMellin_rawY₂_eq_physicalY₂
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b : ℝ} {χ : ℝ→ℝ} (c : Fin p→ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
    ∀ w : ℂ, physicalHomogeneousY c a b χ q t d w 1=physicalMellinY₂ q p a b d ε χ c w := by
  intro ε d ha w
  have hD : physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q t d)=
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight q d ε) :=
    actualMellin_rawDensity_eq_physicalDensity hq t hX c hRight ha
  rw [physicalHomogeneousY_second,hD,physicalMellinY₂,cauchySourceTransform,cauchyArcCauchyScale]
  simp [Complex.ofReal_mul,one_div] <;> rfl

/-- One canonical C lens row in a selected open region. none is
the exterior, some true/false are the two signed physical strips.
The region classifier is not the Airy exit correction wedge. -/
def physicalMellinLensRow (region : Option Bool) (q p : ℕ)
    (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell w : ℂ) : Fin 2→ℂ :=
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let f := Complex.exp (weightLog d w)
  let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  ![U.1+U.2*physicalSLensCoefficient region q f φ,U.2]

/-- Across a regular circle arc keep the exact same S before
choosing N⁻¹ or P_Airy⁻¹: it is B's physicalYUSRow with the
literal C Mellin gauge, polynomial, Y₂, f and phase. -/
theorem actualMellin_lensRow_eq_rawYUSRow
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam : ℝ} {χ : ℝ→ℝ} (c : Fin p→ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a →
    ∀ (region : Option Bool) (ell w : ℂ),
      let Y := physicalHomogeneousY c a b χ q t d w
      let G := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
      let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
      physicalMellinLensRow region q p a b u h R lam d ε χ c ell w =
        physicalYUSRow region q ell G (Complex.exp (weightLog d w)) φ (Y 0) (Y 1) := by
  intro ε d ha region ell w Y G φ
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  let g := (q:ℂ)*(G-ell/2)
  let f := Complex.exp (weightLog d w)
  let α := physicalSLensCoefficient region q f φ
  have hY₁ : Y 0=(kernelPolynomial c).eval w := physicalHomogeneousY_first c a b χ q t d w
  have hY₂ : Y 1=physicalMellinY₂ q p a b d ε χ c w :=
    actualMellin_rawY₂_eq_physicalY₂ hq t hX c hRight ha w
  have hE : E=Complex.exp g := by
    unfold E physicalMellinOuterExponential g G rootSheet
    simp only [Complex.ofReal_natCast]
  have hU₁ : U.1=Y 0*Complex.exp (-g) := by
    change (kernelPolynomial c).eval w/E=_
    rw [hE,hY₁,Complex.exp_neg,div_eq_mul_inv]
  have hU₂ : U.2=Y 1*Complex.exp g := by
    change physicalMellinY₂ q p a b d ε χ c w*E=_
    rw [hY₂,hE]
  obtain ⟨hS₁,hS₂⟩ := physicalYUSRow_entries region q ell G f φ (Y 0) (Y 1)
  funext i
  fin_cases i
  · change U.1+U.2*α=physicalYUSRow region q ell G f φ (Y 0) (Y 1) 0
    rw [hU₁,hU₂]
    exact hS₁.symm
  · change U.2=physicalYUSRow region q ell G f φ (Y 0) (Y 1) 1
    rw [hU₂]
    exact hS₂.symm

end

#print axioms Nuttall.DeficitI.actualMellin_rawDensity_eq_physicalDensity
#print axioms Nuttall.DeficitI.actualMellin_rawY₂_eq_physicalY₂
#print axioms Nuttall.DeficitI.actualMellin_lensRow_eq_rawYUSRow

end Nuttall.DeficitI
