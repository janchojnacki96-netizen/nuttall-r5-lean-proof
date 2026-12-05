import Nuttall.PointWitnessNegativeJetTruncation
import Nuttall.PointWitnessNegativeJetRetained
import Nuttall.WitnessGridIntervalCheck

namespace Nuttall

open W5
open scoped BigOperators

/-- Scale the interval for indices 1 through N-1 exactly by 256^(-k-1). -/
def witnessEvenOriginJetFiniteInterval (D : ℤ) (πI q : FixedIntInterval)
    (k N : ℕ) : QInterval :=
  let v : ℚ := 1/(256:ℚ)^(k+1)
  (⟨v,v⟩ : QInterval).mul ((witnessEvenOriginJetRetained D πI q k (N-1)).asQInterval D)

theorem witnessEvenOriginJetFiniteInterval_containsReal {D : ℤ} (hD : 0 < D)
    {πI q : FixedIntInterval} (hπ : (πI.asQInterval D).ContainsReal Real.pi)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-Real.pi)))
    {k N : ℕ} (he : Even k) (hN : 1 ≤ N) :
    (witnessEvenOriginJetFiniteInterval D πI q k N).ContainsReal
      (∑ n ∈ Finset.range N,
        auxiliaryWeightedSummand (phiJetPolynomial k) n 0 / (256:ℝ)^(k+1)) := by
  let f (n : ℕ) := auxiliaryWeightedSummand (phiJetPolynomial k) n 0
  have hz : f 0 = 0 := by
    simp [f, auxiliaryWeightedSummand_origin]
  have hsum : ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range (N-1), f (i+1) := by
    conv_lhs => rw [show N = (N-1)+1 by omega, Finset.sum_range_succ', hz, add_zero]
  let v : ℚ := 1/(256:ℚ)^(k+1)
  have hv : (⟨v,v⟩ : QInterval).ContainsReal (1/(256:ℝ)^(k+1)) := by
    simp [v, QInterval.ContainsReal]
  have H := QInterval.mul_containsReal hv
    (witnessEvenOriginJetRetained_containsReal D hD hπ hq k (N-1) he)
  change (witnessEvenOriginJetFiniteInterval D πI q k N).ContainsReal
    (∑ i ∈ Finset.range N, f i / (256:ℝ)^(k+1))
  rw [← Finset.sum_div, hsum, div_eq_inv_mul]
  simpa only [one_div, witnessEvenOriginJetFiniteInterval, v, f] using H

/-- Transfer a checked finite box to the actual derivative, adding the
analytic allowance for the omitted theta tail. -/
theorem witnessEvenOriginJetFiniteInterval_check {D d c e : ℤ} (hD : 0 < D) (hd : 0 < d)
    {πI q : FixedIntInterval} (hπ : (πI.asQInterval D).ContainsReal Real.pi)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-Real.pi)))
    {P k N : ℕ} (hP : 1024 ≤ P) (hk : k ≤ 299) (he : Even k) (hN : 1 ≤ N)
    (hcut : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*Real.pi)
    (H : witnessGridIntervalCheck d c e (witnessEvenOriginJetFiniteInterval D πI q k N) = true) :
    |(256:ℝ)^(-1-(k:ℤ)) *
      ((-1:ℝ)^k * iteratedDeriv k W5.Phi 0) - (c:ℝ)/(d:ℝ)| ≤
        (2:ℝ)^(-(P:ℤ)) + (e:ℝ)/(d:ℝ) := by
  have Hα := abs_witness_even_originJet_truncation hP hk he hcut
  have Hβ := abs_witnessGridIntervalCheck hd
    (witnessEvenOriginJetFiniteInterval_containsReal hD hπ hq he hN) H
  rw [abs_sub_comm] at Hβ
  exact (abs_sub_le _ _ _).trans (add_le_add Hα Hβ)

#print axioms witnessEvenOriginJetFiniteInterval_check

end Nuttall
