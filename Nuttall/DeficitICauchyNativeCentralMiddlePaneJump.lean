import Nuttall.DeficitICauchyNativeCentralMiddlePaneH
import Nuttall.DeficitIMellinActualOuterLipHJump

/-! The same raw pane banks have the exact D9 Euclidean jump, with
the EXISTING quantitative physicalOuterLensDelta, not a new delta
chosen from the limiting row. No global jump-family or norm audit
is inferred here. -/

noncomputable section
open Complex Set MeasureTheory
open Nuttall.DeficitI.JumpAlgebra Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Matrix

namespace Nuttall.DeficitI

theorem d8PhysicalOuterLensDelta_eq_actual_mellin_jump_sub_one
    (q : ℕ) (a b d : ℝ) (χ : ℝ → ℝ) (w φ : ℂ) :
    let N := actualD7OuterUnit a b d χ (deriv χ) w
    let f := Complex.exp (weightLog d w)
    let coeff := f⁻¹*Complex.exp (-((q:ℂ)*φ))
    physicalOuterLensDelta a b d (q:ℝ) χ (deriv χ) w φ =
      (N:Mat2)*lower coeff*(↑N⁻¹:Mat2)-1 := by
  intro N f coeff
  let I₀ := szegoInfinity a b χ (deriv χ) (weightLog d)
  let γ := curvedGamma a b χ w
  let D₀ := szegoFunction a b χ (deriv χ) (weightLog d) w
  have h := outerLensDelta_eq_conjugated_lower_sub_one
    (dinf:=I₀) (g:=γ) (d:=D₀) (q:=(q:ℝ)) (f:=f) (φ:=φ)
    (szegoInfinity_ne_zero _ _ _ _ _) (curvedGamma_ne_zero _ _ _ _) (Complex.exp_ne_zero _)
  obtain ⟨hN,hNi⟩ := actualD7OuterUnit_value a b d χ (deriv χ) w
  change (N:Mat2) = OuterModel.outerModel I₀ γ D₀ at hN
  change (↑N⁻¹:Mat2) = OuterModel.outerModelInv I₀ γ D₀ at hNi
  rw [hN,hNi]
  simpa only [physicalOuterLensDelta,Complex.ofReal_natCast,I₀,γ,D₀,f,coeff,neg_mul] using h

theorem d8ActualMellinLipRawRow_jump_physicalDelta
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) (ell w : ℂ) (right : Bool) :
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    let Hplus := raw (if right then some false else none) w
    let Hminus := raw (if right then none else some true) w
    let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let Δ := physicalOuterLensDelta a b d (q:ℝ) χ (deriv χ) w φ
    Hplus = d8RowMul Hminus (1+Δ) := by
  intro raw Hplus Hminus φ Δ
  let N := actualD7OuterUnit a b d χ (deriv χ) w
  let coeff := (Complex.exp (weightLog d w))⁻¹*Complex.exp (-((q:ℂ)*φ))
  let J := (N:Mat2)*lower coeff*(↑N⁻¹:Mat2)
  have hΔ : Δ = J-1 :=
    d8PhysicalOuterLensDelta_eq_actual_mellin_jump_sub_one q a b d χ w φ
  have hJ : 1+Δ=J := by rw [hΔ]; abel
  have hInv : (↑N⁻¹:Mat2) = physicalMellinOuterModelInv a b d χ w :=
    (actualD7OuterUnit_value a b d χ (deriv χ) w).2
  rw [hJ]
  change raw (if right then some false else none) w =
    d8RowMul (raw (if right then none else some true) w) J
  dsimp only [raw,d8ActualMellinLipRawRow,d8RowMul,WithLp.ofLp_toLp]
  rw [← hInv]
  have hB := actual_mellin_outer_lip_H_pointwise_jump q p a b u h R lam d ε χ c ell w (!right)
  cases right
  · exact congrArg (WithLp.toLp 2) hB
  · exact congrArg (WithLp.toLp 2) hB

end Nuttall.DeficitI
