import Nuttall.WitnessExpIntervalLight

namespace Nuttall

open W5

/-- Pre-round one Taylor coefficient. This work is shared across all
nodes of a scan instead of repeated for each exponential. -/
def witnessPrepareTaylorCoefficient (D : ℤ) (c : ℚ) : FixedIntInterval :=
  witnessFixedRound D ⟨c,c⟩

def witnessFixedHornerPrepared (D : ℤ) (a : FixedIntInterval) :
    List FixedIntInterval → FixedIntInterval
  | [] => ⟨0,0⟩
  | c :: cs => c.add (a.mul D (witnessFixedHornerPrepared D a cs))

theorem witnessFixedHornerPrepared_eq (D : ℤ) (a : FixedIntInterval) (cs : List ℚ) :
    witnessFixedHornerPrepared D a (cs.map (witnessPrepareTaylorCoefficient D)) =
      witnessFixedHorner D a cs := by
  induction cs with
  | nil =>
    change (⟨0,0⟩ : FixedIntInterval) = ⟨0*D,0*D⟩
    rw [zero_mul]
  | cons c cs ih => simp only [List.map_cons, witnessFixedHornerPrepared,
      witnessFixedHorner, witnessPrepareTaylorCoefficient, ih]

/-- The list of fixed-point coefficients and the exact rational Taylor
remainder for reuse at several arguments. -/
def witnessExpPrepare (D : ℤ) (n : ℕ) : List FixedIntInterval × ℚ :=
  ((List.ofFn (fun k : Fin n => 1/(k.val.factorial:ℚ))).map
    (witnessPrepareTaylorCoefficient D), 2/(n.factorial:ℚ))

def witnessExpIntervalPrepared (D : ℤ) (prep : List FixedIntInterval × ℚ)
    (s : ℕ) (a b : ℚ) : QInterval :=
  let I : QInterval := ⟨a/2^s,b/2^s⟩
  let P := (witnessFixedHornerPrepared D (witnessFixedRound D I) prep.1).asQInterval D
  let Q : QInterval := ⟨P.lo-prep.2,P.hi+prep.2⟩
  (witnessFixedPow2 D (witnessFixedRound D Q) s).asQInterval D

theorem witnessExpIntervalPrepared_eq (D : ℤ) (n s : ℕ) (a b : ℚ) :
    witnessExpIntervalPrepared D (witnessExpPrepare D n) s a b =
      witnessExpIntervalLight D n s a b := by
  simp only [witnessExpIntervalPrepared, witnessExpPrepare,
    witnessFixedHornerPrepared_eq, witnessExpIntervalLight]
  rfl

#print axioms witnessExpIntervalPrepared_eq

end Nuttall
