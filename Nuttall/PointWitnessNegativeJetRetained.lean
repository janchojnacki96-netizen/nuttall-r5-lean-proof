import Nuttall.WitnessNegativePolynomialArray
import Nuttall.WitnessNegativePolynomialMap
import Nuttall.WitnessFixedHorner
import Nuttall.WitnessNativeThetaFiniteState
import Nuttall.PhiJetSeries

namespace Nuttall

open W5 Polynomial
open scoped BigOperators Polynomial

private def witnessNegativeJetRationalCoefficients (k : ℕ) : List ℚ :=
  List.ofFn (fun j : Fin (k+3) => (((witnessNegJetCoefficients k)[j.val]?.getD 0 : ℤ) : ℚ))

private theorem witnessNegativeJetRationalCoefficients_eval (k : ℕ) (u : ℝ) :
    witnessFixedRealEval (witnessNegativeJetRationalCoefficients k) u =
      ((witnessNegJetPolynomial k).map (Int.castRingHom ℝ)).eval u := by
  rw [witnessNegativeJetRationalCoefficients, witnessFixedRealEval_ofFn, eval_map,
    witnessNegJetPolynomial_eval₂]
  simp only [Rat.cast_intCast]
  exact Fin.sum_univ_eq_sum_range
    (fun j => (((witnessNegJetCoefficients k)[j]?.getD 0 : ℤ) : ℝ) * u^j) (k+3)

private theorem witnessEvenNegJet_originTerm (k j : ℕ) (he : Even k) :
    auxiliaryWeightedSummand (phiJetPolynomial k) j 0 =
      ((witnessNegJetPolynomial k).map (Int.castRingHom ℝ)).eval ((j:ℝ)^2*Real.pi) *
      Real.exp (-Real.pi)^(j^2) := by
  have hh : (-1:ℝ)^k = 1 := by
    obtain ⟨m,rfl⟩ := he
    rw [← two_mul, pow_mul]
    norm_num
  rw [auxiliaryWeightedSummand_origin, map_witnessNegJetPolynomial]
  simp only [phiJetPolynomial, hh, eval_mul, eval_C, eval_X]
  ring

/-- Finite interval for the contribution at n=j+1 to one even
origin derivative of the actual kernel. -/
def witnessEvenOriginJetTerm (D : ℤ) (πI q : FixedIntInterval) (k j : ℕ) : FixedIntInterval :=
  let x := witnessScaleInt πI ((j+1)^2)
  let poly := witnessFixedHorner D x (witnessNegativeJetRationalCoefficients k)
  poly.mul D (witnessThetaPowerState D q j).1

theorem witnessEvenOriginJetTerm_containsReal (D : ℤ) (hD : 0 < D)
    {πI q : FixedIntInterval} (hπ : (πI.asQInterval D).ContainsReal Real.pi)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-Real.pi)))
    (k j : ℕ) (he : Even k) :
    ((witnessEvenOriginJetTerm D πI q k j).asQInterval D).ContainsReal
      (auxiliaryWeightedSummand (phiJetPolynomial k) (j+1) 0) := by
  have hx := witnessScaleInt_containsReal D hπ ((j+1)^2)
  rw [Nat.cast_pow] at hx
  have hp := witnessFixedHorner_containsReal D hD hx (witnessNegativeJetRationalCoefficients k)
  rw [witnessNegativeJetRationalCoefficients_eval] at hp
  have hq' := (witnessThetaPowerState_containsReal D hD hq j).1
  rw [witnessEvenNegJet_originTerm k (j+1) he]
  exact FixedIntInterval.mul_containsReal D hD _ _ _ _ hp hq'

/-- The box for the retained terms indexed 1 through N. -/
def witnessEvenOriginJetRetained (D : ℤ) (πI q : FixedIntInterval) (k : ℕ) :
    ℕ → FixedIntInterval
  | 0 => ⟨0,0⟩
  | N+1 => (witnessEvenOriginJetRetained D πI q k N).add
      (witnessEvenOriginJetTerm D πI q k N)

theorem witnessEvenOriginJetRetained_containsReal (D : ℤ) (hD : 0 < D)
    {πI q : FixedIntInterval} (hπ : (πI.asQInterval D).ContainsReal Real.pi)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-Real.pi)))
    (k N : ℕ) (he : Even k) :
    ((witnessEvenOriginJetRetained D πI q k N).asQInterval D).ContainsReal
      (∑ j ∈ Finset.range N, auxiliaryWeightedSummand (phiJetPolynomial k) (j+1) 0) := by
  induction N with
  | zero => simp [witnessEvenOriginJetRetained, FixedIntInterval.asQInterval, QInterval.ContainsReal]
  | succ N ih =>
    rw [witnessEvenOriginJetRetained, FixedIntInterval.asQInterval_add, Finset.sum_range_succ]
    exact QInterval.add_containsReal ih (witnessEvenOriginJetTerm_containsReal D hD hπ hq k N he)

#print axioms witnessEvenOriginJetRetained_containsReal

end Nuttall
