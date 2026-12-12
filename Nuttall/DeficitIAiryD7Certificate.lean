import Nuttall.DeficitIAiryUniformMatching
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

def d7AuxConstant (c K W : ℝ) : ℝ :=
  K^2*W^2*4/c^(3/2 : ℝ)

def d7CircleConstant (c K W M : ℝ) : ℝ :=
  d7AuxConstant c K W + 2*K^2*M

/-- Common quantitative budget for both circles.

The half-smallness condition also permits
the inverse orientation of the circle jump. -/
structure D7CircleBudget
    (q ρ κ ε c K W M : ℝ) : Prop where
  hq : 0 < q
  hρ : 0 < ρ
  hc : 0 < c
  hK : 0 ≤ K
  hW : 0 ≤ W
  hM : 0 ≤ M

  habs :
    q*ρ^(3/2 : ℝ) *
      Real.exp (-(q*κ*ε*ρ^(3/2 : ℝ))) ≤ 1

  hhalf :
    d7CircleConstant c K W M /
      (q*ρ^2) ≤ 1/2

/-- Obtain the common budget in either of the
two manuscript regimes.

The actual epsilon lower bound can be supplied
by d7_epsilon_lower_of_lambert.

The uniform geometric constant b remains
an explicit input. -/
theorem d7_circle_budget_of_manuscript
    (q ρ κ ε c K W M b : ℝ)

    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)
    (hc : 0 < c)
    (hK : 0 ≤ K)
    (hW : 0 ≤ W)
    (hM : 0 ≤ M)

    (hb : 0 < b)
    (hκ : b ≤ κ)
    (hε : 1/Real.log q ≤ ε)

    (hradius :
      ρ = 1/(Real.log q)^2 ∨
      ρ = 1/(Real.log q)^3)

    (hthreshold :
      40320 ≤ b*Real.log q)

    (hsmall :
      40320*(2*d7CircleConstant c K W M)
        ≤ (Real.log q)^2) :

    D7CircleBudget q ρ κ ε c K W M := by

  have hLp : 0 < Real.log q := by
    linarith

  have ha :
      b/Real.log q ≤ κ*ε := by

    calc
      _ = b*(1/Real.log q) := by
        ring

      _ ≤ _ :=
        mul_le_mul hκ hε
          (by positivity)
          (hb.le.trans hκ)

  obtain ⟨hlo, _⟩ :=
    d7_manuscript_radius_bounds
      (Real.log q) ρ hL hradius

  have hρ : 0 < ρ :=
    (show 0 < 1/(Real.log q)^3 by
      positivity).trans_le hlo

  have H :=
    d7_manuscript_absorption
      q ρ (κ*ε) b
      (2*d7CircleConstant c K W M)
      hq hL hb hradius ha
      hthreshold hsmall

  refine ⟨hq, hρ, hc, hK, hW, hM, ?_, ?_⟩

  · simpa only [mul_assoc] using H.1

  · have H' := H.2
    rw [mul_div_assoc] at H'
    linarith only [H']

/-- Physical inputs at a paired upper/lower
circle trace.

This is an input record, not an assertion that
the actual contour has already been constructed. -/
structure D7CircleTrace
    (q ρ κ ε c K W M : ℝ) where

  Nu : Matˣ
  F : Matˣ
  Nl : Matˣ

  S : Sector
  z : ℂ
  l : ℂ
  θ : ℝ

  f : ℂ
  φ : ℂ
  inside : Bool

  Pl : Mat

  hscale :
    z = ((q^(2/3 : ℝ) : ℝ) : ℂ)*l

  hl : c*ρ ≤ ‖l‖

  hθ : d7SectorAngle S θ

  hpolar :
    z = (‖z‖ : ℂ)*d7Phase θ

  hNu :
    ‖(Nu : Mat)‖ ≤ K/ρ^(1/4 : ℝ)

  hNui :
    ‖(↑Nu⁻¹ : Mat)‖ ≤ K/ρ^(1/4 : ℝ)

  hF : ‖(F : Mat)‖ ≤ W

  hFi : ‖(↑F⁻¹ : Mat)‖ ≤ W

  hf : ‖f‖ ≤ M

  hphase : inside = true →
    φ.re ≤ -(κ*ε*ρ^(3/2 : ℝ))

  hNl :
    (Nl : Mat) =
      d7Reflection false (Nu : Mat)

  hPl :
    Pl =
      d7Reflection false
        (d7ShiftExit inside
          (d7PhysicalParametrix Nu F S z θ)
          (d7ExitCoefficient f φ q))

variable {q ρ κ ε c K W M : ℝ}

def d7CircleUpper
    (T : D7CircleTrace q ρ κ ε c K W M) :
    Mat :=
  d7ShiftExit T.inside
    (d7PhysicalParametrix
      T.Nu T.F T.S T.z T.θ)
    (d7ExitCoefficient T.f T.φ q)

/-- false selects the upper endpoint;
true selects the lower endpoint. -/
def d7CircleMatching
    (T : D7CircleTrace q ρ κ ε c K W M)
    (lower : Bool) : Mat :=
  if lower then
    T.Pl*(↑T.Nl⁻¹ : Mat)
  else
    d7CircleUpper T*(↑T.Nu⁻¹ : Mat)

/-- Both possible orientations of a circle jump. -/
def d7CircleJump
    (T : D7CircleTrace q ρ κ ε c K W M)
    (lower reverse : Bool) : Mat :=
  if reverse then
    (d7CircleMatching T lower)⁻¹
  else
    d7CircleMatching T lower

/-- Reuse the physical determinant theorem
to obtain a genuine matrix unit. -/
private def d7CertificateAiryUnit
    (z : ℂ) (S : Sector) : Matˣ where
  val := physicalAiryMatrix z S
  inv := (physicalAiryMatrix z S)⁻¹

  val_inv := Matrix.mul_nonsing_inv _ (by
    rw [physicalAiryMatrix_det]
    exact isUnit_one)

  inv_val := Matrix.nonsing_inv_mul _ (by
    rw [physicalAiryMatrix_det]
    exact isUnit_one)

private def d7CertificateShearUnit
    (v : ℂ) : Matˣ :=
  ⟨d7ExitShear v,
    d7ExitShear (-v),
    (d7ExitShear_inverse v).1,
    (d7ExitShear_inverse v).2⟩

/-- The actual shifted upper model is invertible.

No invertibility hypothesis on the Airy matrix
or the shifted model is added. -/
theorem d7CircleUpper_isUnit
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M) :
    IsUnit (d7CircleUpper T) := by

  have hz :=
    d7_scaled_point_ne_zero
      B.hq B.hρ B.hc T.hl T.hscale

  let U : Matˣ :=
    T.Nu*T.F*
      (d7B0Unit T.z T.θ hz)⁻¹*
      d7CertificateAiryUnit T.z T.S*
      (d7RightUnit T.z T.θ)⁻¹*
      T.F⁻¹

  have hU :
      (U : Mat) =
        d7PhysicalParametrix
          T.Nu T.F T.S T.z T.θ :=
    rfl

  let v := d7ExitCoefficient T.f T.φ q

  cases h : T.inside

  · refine ⟨U, ?_⟩

    simpa only [d7CircleUpper,
      d7ShiftExit, h, Bool.false_eq_true,
      if_false] using hU

  · refine ⟨U*d7CertificateShearUnit v, ?_⟩

    change (U : Mat)*d7ExitShear v =
      d7CircleUpper T

    rw [hU]

    simp [d7CircleUpper, d7ShiftExit, h, v]

/-- Invertibility of both actual matching matrices.

For the lower endpoint use the already verified
reflection unit rather than recomputing Airy data. -/
theorem d7CircleMatching_isUnit
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (lower : Bool) :
    IsUnit (d7CircleMatching T lower) := by

  obtain ⟨U,hU⟩ :=
    d7CircleUpper_isUnit T B

  cases lower

  · refine ⟨U*T.Nu⁻¹, ?_⟩

    simp only [Units.val_mul, hU,
      d7CircleMatching,
      Bool.false_eq_true, if_false]

  · refine
      ⟨d7ReflectionUnit false U*T.Nl⁻¹, ?_⟩

    simp only [Units.val_mul,
      d7ReflectionUnit_val, hU,
      d7CircleMatching, if_true,
      T.hPl, d7CircleUpper]

/-- Reuse the physical matching adapter,
the absorbed upper estimate and reflection.

There is no auxiliary matching-error
hypothesis in this theorem. -/
theorem d7_circle_forward_bound
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (lower : Bool) :

    ‖d7CircleMatching T lower - 1‖ ≤
      d7CircleConstant c K W M /
        (q*ρ^2) := by

  let A := d7AuxConstant c K W
  have hc := B.hc
  have hM := B.hM
  have hq := B.hq
  have hρ := B.hρ

  have hA : 0 ≤ A := by
    unfold A d7AuxConstant
    positivity

  have hAC :
      A ≤ d7CircleConstant c K W M := by

    unfold d7CircleConstant

    exact le_add_of_nonneg_right
      (by positivity)

  have hsmall : A/(q*ρ^2) ≤ 1 := by

    calc
      _ ≤ d7CircleConstant c K W M /
          (q*ρ^2) :=
        div_le_div_of_nonneg_right
          hAC (by positivity)

      _ ≤ 1/2 := B.hhalf

      _ ≤ 1 := by norm_num

  have haux :
      ‖d7PhysicalParametrix
          T.Nu T.F T.S T.z T.θ *
            (↑T.Nu⁻¹ : Mat)-1‖ ≤
        A/(q*ρ^2) :=

    d7_physical_endpoint_matching_bound
      T.Nu T.F T.S T.z T.θ
      B.hq B.hρ B.hc
      T.hscale T.hl T.hθ T.hpolar
      T.hNu T.hNui T.hF T.hFi

  have H :=
    d7_uniform_matching_both
      T.Nu T.Nl
      (d7PhysicalParametrix
        T.Nu T.F T.S T.z T.θ)
      T.Pl T.inside T.f T.φ
      q κ ε ρ K M A
      B.hq B.hρ B.hK hA
      haux T.hNu T.hNui T.hf
      T.hphase hsmall B.habs
      T.hNl T.hPl

  cases lower

  · exact H.1

  · exact H.2

/-- Quantitative inverse perturbation estimate.

The inverse already exists; no Neumann-series
construction is needed. -/
theorem d7_unit_inverse_matching_bound
    (U : Matˣ) (δ : ℝ)

    (hδ : ‖(U : Mat)-1‖ ≤ δ)

    (hhalf : δ ≤ 1/2) :

    ‖(↑U⁻¹ : Mat)-1‖ ≤ 2*δ := by

  have hδ₀ : 0 ≤ δ :=
    (norm_nonneg _).trans hδ

  have he :
      (↑U⁻¹ : Mat)-1 =
        -((U : Mat)-1)*(↑U⁻¹ : Mat) := by

    rw [neg_mul, sub_mul,
      Units.mul_inv, one_mul, neg_sub]

  have hi :
      ‖(↑U⁻¹ : Mat)‖ ≤
        ‖(↑U⁻¹ : Mat)-1‖+1 := by

    calc
      _ = ‖((↑U⁻¹ : Mat)-1)+1‖ := by
        rw [sub_add_cancel]

      _ ≤ _ := by
        simpa only [norm_one] using
          norm_add_le
            ((↑U⁻¹ : Mat)-1) (1 : Mat)

  have H :
      ‖(↑U⁻¹ : Mat)-1‖ ≤
        δ*(‖(↑U⁻¹ : Mat)-1‖+1) := by

    calc
      _ =
        ‖-((U : Mat)-1)*(↑U⁻¹ : Mat)‖ := by
          rw [he]

      _ ≤ ‖(U : Mat)-1‖ *
            ‖(↑U⁻¹ : Mat)‖ := by

        have H := Matrix.linfty_opNorm_mul (-((U : Mat)-1)) (↑U⁻¹ : Mat)
        have hn : ‖-((U : Mat)-1)‖ = ‖(U : Mat)-1‖ := by
          simp only [Matrix.linfty_opNorm_def, Matrix.neg_apply, nnnorm_neg]
        rwa [hn] at H

      _ ≤ _ :=
        mul_le_mul hδ hi
          (norm_nonneg _) hδ₀

  have H' :=
    mul_le_mul_of_nonneg_right
      hhalf
      (norm_nonneg ((↑U⁻¹ : Mat)-1))

  nlinarith only [H,H']

/-- Uniform bound for all four combinations:
upper/lower and forward/inverse orientation. -/
theorem d7_circle_jump_bound
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (lower reverse : Bool) :

    ‖d7CircleJump T lower reverse - 1‖ ≤

      2*(d7CircleConstant c K W M /
        (q*ρ^2)) := by

  let δ := d7CircleConstant c K W M /
    (q*ρ^2)

  have hQ :
      ‖d7CircleMatching T lower-1‖ ≤ δ :=
    d7_circle_forward_bound T B lower

  have hδ₀ : 0 ≤ δ :=
    (norm_nonneg _).trans hQ

  cases reverse

  · change
      ‖d7CircleMatching T lower-1‖ ≤ 2*δ

    exact hQ.trans (by linarith)

  · obtain ⟨U,hU⟩ :=
      d7CircleMatching_isUnit T B lower

    have hUbound : ‖(U : Mat)-1‖ ≤ δ := by
      rw [hU]
      exact hQ

    change
      ‖(d7CircleMatching T lower)⁻¹-1‖ ≤
        2*δ

    rw [← hU, ← Matrix.coe_units_inv U]

    exact d7_unit_inverse_matching_bound
      U δ hUbound B.hhalf

/-- D8 interface on both endpoint circles.

The index type may distinguish different traces
at contour junctions.

The coverage hypotheses identify every actual
circle jump with a certified physical trace.
They are not derived from abstract geometry. -/
theorem d7_circle_family_bound
    {ι : Type*}

    (Γu Γl : Set ι)
    (J : ι → Mat)

    (B : D7CircleBudget q ρ κ ε c K W M)

    (hcoverU : ∀ x ∈ Γu,
      ∃ (T : D7CircleTrace q ρ κ ε c K W M)
        (reverse : Bool),
        J x = d7CircleJump T false reverse)

    (hcoverL : ∀ x ∈ Γl,
      ∃ (T : D7CircleTrace q ρ κ ε c K W M)
        (reverse : Bool),
        J x = d7CircleJump T true reverse) :

    ∀ x ∈ Γu ∪ Γl,

      ‖J x-1‖ ≤
        2*(d7CircleConstant c K W M /
          (q*ρ^2)) := by

  intro x hx

  rcases hx with hu | hl

  · obtain ⟨T,reverse,hJ⟩ :=
      hcoverU x hu

    rw [hJ]

    exact d7_circle_jump_bound
      T B false reverse

  · obtain ⟨T,reverse,hJ⟩ :=
      hcoverL x hl

    rw [hJ]

    exact d7_circle_jump_bound
      T B true reverse

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_circle_budget_of_manuscript
#print axioms Nuttall.DeficitI.Airy.Saddle.d7CircleMatching_isUnit
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_circle_forward_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_unit_inverse_matching_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_circle_jump_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_circle_family_bound

