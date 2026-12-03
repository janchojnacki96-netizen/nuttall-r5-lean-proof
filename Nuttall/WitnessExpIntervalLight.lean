import Nuttall.WitnessTranscendentalTaylor
import Nuttall.WitnessFixedHorner

namespace Nuttall

open W5
open scoped BigOperators

private def witnessExpCoefficients (n : ℕ) : List ℚ :=
  List.ofFn fun k : Fin n => 1/(k.val.factorial:ℚ)

private theorem witnessExpCoefficients_eval (n : ℕ) (x : ℝ) :
    witnessFixedRealEval (witnessExpCoefficients n) x =
      (witnessExpPartial (x:ℂ) n).re := by
  rw [witnessExpCoefficients,witnessFixedRealEval_ofFn,witnessExpPartial]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((1/(k.factorial:ℚ):ℚ):ℝ)*x^k) n]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have H : ((x:ℂ)^k/(k.factorial:ℂ)) =
      ((x^k/(k.factorial:ℝ):ℝ):ℂ) := by push_cast <;> rfl
  rw [H,Complex.ofReal_re]
  push_cast
  ring

/-- Directed interval exp on either sign, with a user-selected
Taylor order and dyadic range reduction exponent. -/
def witnessExpIntervalLight (D : ℤ) (n s : ℕ) (a b : ℚ) : QInterval :=
  let I : QInterval := ⟨a/2^s,b/2^s⟩
  let P := (witnessFixedHorner D (witnessFixedRound D I) (witnessExpCoefficients n)).asQInterval D
  let R : ℚ := 2/(n.factorial:ℚ)
  let reduced : QInterval := ⟨P.lo-R,P.hi+R⟩
  (witnessFixedPow2 D (witnessFixedRound D reduced) s).asQInterval D

theorem witnessExpIntervalLight_containsReal {D : ℤ} (hD : 0 < D) {n s : ℕ} (hn : 1 ≤ n)
    {a b : ℚ} {x : ℝ} (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ))
    (hsmall : |x/(2:ℝ)^s| ≤ 1) :
    (witnessExpIntervalLight D n s a b).ContainsReal (Real.exp x) := by
  let I : QInterval := ⟨a/2^s,b/2^s⟩
  let y := x/(2:ℝ)^s
  let G := witnessFixedRound D I
  let P := (witnessFixedHorner D G (witnessExpCoefficients n)).asQInterval D
  let R : ℚ := 2/(n.factorial:ℚ)
  let Q : QInterval := ⟨P.lo-R,P.hi+R⟩
  have hy : I.ContainsReal y := by
    constructor
    · simpa [I,y] using div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (2:ℝ)^s)
    · simpa [I,y] using div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^s)
  have hp := witnessFixedHorner_containsReal D hD (witnessFixedRound_containsReal hD hy)
    (witnessExpCoefficients n)
  change P.ContainsReal (witnessFixedRealEval (witnessExpCoefficients n) y) at hp
  rw [witnessExpCoefficients_eval] at hp
  have hErr := abs_le.mp (witness_realExp_partial_bound hsmall hn)
  have hr : (R:ℝ) = 2/(n.factorial:ℝ) := by dsimp [R]; push_cast <;> rfl
  have hQ : Q.ContainsReal (Real.exp y) := by
    constructor
    · change ((P.lo-R:ℚ):ℝ) ≤ Real.exp y
      rw [Rat.cast_sub,hr]
      linarith only [hp.1,hErr.1]
    · change Real.exp y ≤ ((P.hi+R:ℚ):ℝ)
      rw [Rat.cast_add,hr]
      linarith only [hp.2,hErr.2]
  have H := witnessFixedPow2_containsReal D hD (witnessFixedRound_containsReal hD hQ) s
  change (witnessExpIntervalLight D n s a b).ContainsReal ((Real.exp y)^(2^s)) at H
  have he : (Real.exp y)^(2^s) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    push_cast
    field_simp
  rwa [he] at H

#print axioms witnessExpIntervalLight_containsReal

end Nuttall
