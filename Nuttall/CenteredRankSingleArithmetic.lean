import Nuttall.CenteredRankPureArithmetic
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open private scale rnd clipped shift score rawFromBank coeffBank from Nuttall.CenteredRankPureArithmetic

/-- Check only one leading matrix order in a translated cell. Its bank
contains none of the other orders, and the dyadic tree may stop at a
different depth for each order. -/
private def singleCell (raw : ℕ → ℕ → Box → Array (Array Box))
    (M q b K H j : ℕ) : Bool :=
  let I := clipped H b K j
  decide (I.hi < I.lo) ||
    (decide (0 < I.lo) && decide (score raw M q K (rnd I) (shift I) < scale^2))

private def singleTree (raw : ℕ → ℕ → Box → Array (Array Box))
    (M q b K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,H,j => singleCell raw M q b K H j
  | depth+1,H,j => singleCell raw M q b K H j ||
      (singleTree raw M q b K depth (2*H) (2*j) &&
        singleTree raw M q b K depth (2*H) (2*j+1))

def checkSingleChunk (r q b K j len : ℕ) : Bool :=
  let M := r+q-2
  let A := coeffBank M q
  let raw := fun (_ _ : ℕ) D => rawFromBank M q A D
  (List.range' j len).all (singleTree raw M q b K 4 128)

end Nuttall.CenteredPure
