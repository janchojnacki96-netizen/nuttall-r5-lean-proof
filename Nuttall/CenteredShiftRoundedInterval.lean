import Nuttall.CenteredShiftInterval
import Nuttall.CenteredIntegerRounding

namespace Nuttall

open SmallShiftInterval (Box)

private def roundedMidpoint (D : Box) : ℤ := (D.lo+D.hi)/2
private def roundedRadius (D : Box) : ℕ :=
  max (roundedMidpoint D-D.lo).natAbs (D.hi-roundedMidpoint D).natAbs

def centeredRawShiftRounded (M : ℕ) (D : Box)
    (T : CenteredBoxTranslation M D) (A : ℕ → ℤ) : Box :=
  let B := T.translate A
  let R := centeredIntegerRemainder B M (roundedRadius D)
  roundCenteredPower M (B 0-(R:ℤ)) (B 0+(R:ℤ))

theorem centeredRawShiftRounded_eq (M : ℕ) (D : Box)
    (T : CenteredBoxTranslation M D) (A : ℕ → ℤ) :
    centeredRawShiftRounded M D T A = centeredRawShiftBoxWithTranslation M D T A := by
  unfold centeredRawShiftRounded
  dsimp only
  rw [roundCenteredPower_eq]
  rfl

#print axioms centeredRawShiftRounded_eq

end Nuttall
