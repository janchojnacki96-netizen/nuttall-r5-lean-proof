import Nuttall.DeficitIOuterModel
import Nuttall.DeficitIJumpAlgebra

namespace Nuttall.DeficitI
open Complex JumpAlgebra OuterModel
open scoped Matrix
noncomputable section

/-- Exact regular K receipt: take the actual upward Y jump, the
literal Mellin scalar coefficient, the two actual opening shears,
and the actual Szegő/quarter-root products. The oriented difference
of the exterior H banks is zero. -/
theorem regular_K_exterior_H_two_banks_equal
    {Ym Yp : Row2} {Fm fm tm tp dinf gm gp dm dp : ℂ}
    (hY : Yp=Ym ᵥ* upper Fm)
    (htm : tm≠0) (htp : tp≠0) (hF : Fm*tm*tp=fm) (hf : fm≠0)
    (hi : dinf≠0) (hgm : gm≠0) (hgp : gp=I*gm)
    (hdm : dm≠0) (hdp : dp≠0) (hd : dm*dp=fm) :
    let a := tm*tp⁻¹
    let b := tm⁻¹*tp
    let Sp := (Yp ᵥ* JumpAlgebra.gauge tp) ᵥ* lower (-(fm⁻¹*a))
    let Sm := (Ym ᵥ* JumpAlgebra.gauge tm) ᵥ* lower (fm⁻¹*b)
    Sp ᵥ* outerModelInv dinf gp dp = Sm ᵥ* outerModelInv dinf gm dm := by
  intro a b Sp Sm
  have hab : a*b=1 := by
    dsimp only [a,b]
    field_simp [htm,htp]
  have hU : Yp ᵥ* JumpAlgebra.gauge tp =
      (Ym ᵥ* JumpAlgebra.gauge tm) ᵥ* triangular a fm b := by
    have H := row_transport_jump (A := JumpAlgebra.gauge tm)
      (Ai := JumpAlgebra.gaugeInv tm) (B := JumpAlgebra.gauge tp) hY
      (gauge_inverse tm htm).1
    rw [normalize_jump,hF] at H
    exact H
  have hS : Sp=Sm ᵥ* core fm := lens_core_row hf hab hU
  have hNp : outerModel dinf gp dp = outerModel dinf gm dm*core fm :=
    outerModel_jump hgm hgp hdm hdp hd
  have hgp0 : gp≠0 := hgp.symm ▸ mul_ne_zero Complex.I_ne_zero hgm
  have hpI := outerModel_inverse dinf gp dp hi hgp0 hdp
  have hmI := outerModel_inverse dinf gm dm hi hgm hdm
  have hN : core fm*outerModelInv dinf gp dp = outerModelInv dinf gm dm := by
    calc
      _ = (outerModelInv dinf gm dm * outerModel dinf gm dm)*
          core fm*outerModelInv dinf gp dp := by rw [hmI.2,one_mul]
      _ = outerModelInv dinf gm dm *
          ((outerModel dinf gm dm*core fm)*outerModelInv dinf gp dp) := by
        simp only [mul_assoc]
      _ = _ := by rw [← hNp,hpI.1,mul_one]
  rw [hS,Matrix.vecMul_vecMul,hN]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.regular_K_exterior_H_two_banks_equal
