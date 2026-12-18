import Nuttall.DeficitIIFirstModeAiryCircleTrace
import Nuttall.DeficitID8RowNorm
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Nuttall.DeficitI
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Exact circle jump for a common S trace.

    The units are the genuine outer and
    Airy models, NOT moment matrix inverses. -/
theorem firstModeCircle_commonS_row_jump
    (N P : Matˣ) (S : Fin 2 → ℂ) :
    let J := (P:Mat)*(↑N⁻¹:Mat)
    let Hout :=
      WithLp.toLp 2 (S ᵥ* (↑N⁻¹:Mat))
    let Hin :=
      WithLp.toLp 2 (S ᵥ* (↑P⁻¹:Mat))
    Hout = d8RowMul Hin J ∧
    Hin = d8RowMul Hout J⁻¹ := by

  intro J Hout Hin

  have hJ :
      J = (↑(P*N⁻¹) : Mat) :=
    rfl

  have hJi :
      J⁻¹ = (N:Mat)*(↑P⁻¹:Mat) := by

    rw [hJ,←Matrix.coe_units_inv,
      mul_inv_rev,inv_inv,Units.val_mul]

  have hPJ :
      (↑P⁻¹:Mat)*J = (↑N⁻¹:Mat) := by

    change
      (↑P⁻¹:Mat)*((P:Mat)*(↑N⁻¹:Mat)) =
        (↑N⁻¹:Mat)

    rw [←mul_assoc,Units.inv_mul,one_mul]

  have hNJ :
      (↑N⁻¹:Mat)*J⁻¹ = (↑P⁻¹:Mat) := by

    rw [hJi,←mul_assoc,
      Units.inv_mul,one_mul]

  constructor

  · change
      WithLp.toLp 2 (S ᵥ* (↑N⁻¹:Mat)) =
        WithLp.toLp 2
          ((S ᵥ* (↑P⁻¹:Mat)) ᵥ* J)

    rw [Matrix.vecMul_vecMul,hPJ]

  · change
      WithLp.toLp 2 (S ᵥ* (↑P⁻¹:Mat)) =
        WithLp.toLp 2
          ((S ᵥ* (↑N⁻¹:Mat)) ᵥ* J⁻¹)

    rw [Matrix.vecMul_vecMul,hNJ]

/-- Both circle orientations in exactly
    the D9 form Hplus=Hminus*(1+Delta). -/
theorem firstModeCircle_commonS_D9_jump
    (N P : Matˣ)
    (S : Fin 2 → ℂ)
    (reverse : Bool) :
    let J := (P:Mat)*(↑N⁻¹:Mat)
    let Hout :=
      WithLp.toLp 2 (S ᵥ* (↑N⁻¹:Mat))
    let Hin :=
      WithLp.toLp 2 (S ᵥ* (↑P⁻¹:Mat))
    let Hminus := if reverse then Hout else Hin
    let Hplus := if reverse then Hin else Hout
    let Δ := (if reverse then J⁻¹ else J)-1
    Hplus = d8RowMul Hminus (1+Δ) := by

  intro J Hout Hin Hminus Hplus Δ

  obtain ⟨h₁,h₂⟩ :=
    firstModeCircle_commonS_row_jump N P S

  cases reverse

  · change
      Hout =
        d8RowMul Hin (1+(J-1))

    rw [show 1+(J-1)=J by abel]

    exact h₁

  · change
      Hin =
        d8RowMul Hout (1+(J⁻¹-1))

    rw [show 1+(J⁻¹-1)=J⁻¹ by abel]

    exact h₂

end
end Nuttall.DeficitII
