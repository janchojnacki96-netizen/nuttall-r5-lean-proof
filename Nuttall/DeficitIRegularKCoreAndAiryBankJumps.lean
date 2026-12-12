import Nuttall.DeficitIJumpAlgebra
import Nuttall.DeficitIAiryPrefactorJumps

namespace Nuttall.DeficitI
open Complex JumpAlgebra Airy Airy.Saddle
open scoped Matrix
noncomputable section

/-- Extract the exact weighted jump of the upward physical cut after
opening, before choosing N or P to divide it out. -/
theorem regular_K_S_two_banks_core_jump
    {Ym Yp : Row2} {Fm fm tm tp : ℂ}
    (hY : Yp=Ym ᵥ* upper Fm)
    (htm : tm≠0) (htp : tp≠0) (hF : Fm*tm*tp=fm) (hf : fm≠0) :
    let a := tm*tp⁻¹
    let b := tm⁻¹*tp
    let Sp := (Yp ᵥ* JumpAlgebra.gauge tp) ᵥ* lower (-(fm⁻¹*a))
    let Sm := (Ym ᵥ* JumpAlgebra.gauge tm) ᵥ* lower (fm⁻¹*b)
    Sp = Sm ᵥ* core fm := by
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
  exact lens_core_row hf hab hU

/-- On the regular negative ray of the model, the matched physical
Airy traces have the same weighted core jump as S. Both one-sided N
values and half-weights are retained, rather than identifying them. -/
theorem regular_K_Airy_parametrix_banks_core_jump
    (Nm Np : Mat) (z : ℂ) (hz : z≠0)
    (tm tp f : ℂ) (htm : tm≠0) (htp : tp≠0) (hf : tm*tp=f)
    (hN : Np=Nm*d7WeightedCore f) :
    let Pp := d7Prefactor Np (d7Weight tp) z Real.pi *
      physicalAiryMatrix z Ray.negative.plusSide * d7Tail z Real.pi tp
    let Pm := d7Prefactor Nm (d7Weight tm) z (-Real.pi) *
      physicalAiryMatrix z Ray.negative.minusSide * d7Tail z (-Real.pi) tm
    Pp=Pm*d7WeightedCore f := by
  intro Pp Pm
  let E := d7Prefactor Nm (d7Weight tm) z (-Real.pi)
  let Ψ := physicalAiryMatrix z Ray.negative.minusSide
  let Dm := d7Tail z (-Real.pi) tm
  let Di := d7TailInverse z (-Real.pi) tm
  let Dp := d7Tail z Real.pi tp
  let J := Ray.negative.jump
  have hE := d7_prefactor_negative_no_jump Nm Np z hz tm tp f htm htp hf hN
  have hD : Dm*Di=1 := (d7Tail_inverse_pair z (-Real.pi) tm htm).1
  have hJ : Di*J*Dp=d7WeightedCore f :=
    d7_tail_negative_jump z tm tp f htm htp hf
  dsimp only [Pp, Pm]
  rw [hE, physicalAiryMatrix_jump z Ray.negative]
  change E*(Ψ*J)*Dp = E*Ψ*Dm*d7WeightedCore f
  calc
    _ = (E*Ψ)*(J*Dp) := by simp only [mul_assoc]
    _ = (E*Ψ)*(Dm*Di)*(J*Dp) := by rw [hD,mul_one]
    _ = E*Ψ*Dm*(Di*J*Dp) := by simp only [mul_assoc]
    _ = _ := by rw [hJ]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.regular_K_S_two_banks_core_jump
#print axioms Nuttall.DeficitI.regular_K_Airy_parametrix_banks_core_jump
