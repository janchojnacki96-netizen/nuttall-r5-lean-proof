import Nuttall.DeficitIMellinActualOuterLipDeltaIdentity
import Nuttall.DeficitIMellinActualOuterLipHJump
import Nuttall.DeficitICauchyNativeCentralMiddlePaneH

/-! One literal D8 jump matrix for every upward outer lip. Its
value is the actual analytic B43 field, not a norm witness. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex JumpAlgebra Airy OuterLog LowerEndpointGraph CurvedRoot
open OuterPhysicalPrefactor
open scoped Matrix

set_option autoImplicit false

def d8ActualMellinLipDelta
    (q : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (w : ℂ) : D8JumpMatrix :=
  physicalOuterLensDelta a b d (q:ℝ) χ (deriv χ) w
    (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))

/-- The raw rows installed by the global stopped selector use
the same analytic inverse of N as the actual shear. The
normal-bank labels here are the upward labels proved separately. -/
theorem d8ActualMellinLipRawRows_jump
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (c : Fin p→ℂ) (ell w : ℂ) (leftLip : Bool) :
    let plus : Option Bool := if leftLip then none else some false
    let minus : Option Bool := if leftLip then some true else none
    d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell plus w =
      d8RowMul (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell minus w)
        (1+d8ActualMellinLipDelta q a b u h R lam d ε χ w) := by
  intro plus minus
  let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let N := actualD7OuterUnit a b d χ (deriv χ) w
  let S (r : Option Bool) := physicalMellinLensRow r q p a b u h R lam d ε χ c ell w
  have hJ :
      (↑N : Mat2)*lower ((Complex.exp (weightLog d w))⁻¹*
        Complex.exp (-((q:ℂ)*φ)))*(↑N⁻¹:Mat2) =
        1+d8ActualMellinLipDelta q a b u h R lam d ε χ w := by
    have H := actual_outer_lip_jump_eq_one_add_physicalDelta a b d (q:ℝ) χ (deriv χ) w φ
    simpa only [N,φ,d8ActualMellinLipDelta,Complex.ofReal_natCast] using H
  have hBank := actual_mellin_outer_lip_H_pointwise_jump q p a b u h R lam d ε χ c ell w leftLip
  change S plus ᵥ* (↑N⁻¹ : Mat2) = (S minus ᵥ* (↑N⁻¹ : Mat2)) ᵥ*
    ((↑N : Mat2)*lower ((Complex.exp (weightLog d w))⁻¹*
      Complex.exp (-((q:ℂ)*φ)))*(↑N⁻¹:Mat2)) at hBank
  rw [hJ] at hBank
  have hN : (↑N⁻¹ : Mat2)=physicalMellinOuterModelInv a b d χ w :=
    (actualD7OuterUnit_value a b d χ (deriv χ) w).2
  rw [hN] at hBank
  simpa only [d8ActualMellinLipRawRow,d8RowMul,WithLp.ofLp_toLp,S] using
    congrArg (WithLp.toLp 2) hBank

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualMellinLipRawRows_jump
