import Nuttall.PointWitnessRank500NegativeReplay
import Nuttall.PointWitnessRank500NegativeJetShortReplay

namespace Nuttall

private theorem rank500JetRange_contains (f : ℕ → Bool) {start len k : ℕ}
    (h : (List.range' start len).all f=true) (h₀ : start≤k) (h₁ : k<start+len) :
    f k=true := by
  apply List.all_eq_true.mp h k
  exact List.mem_range'_1.mpr ⟨h₀,h₁⟩

/-- Original replay for 0–79, and the shortened but independently
bounded analytic tail for 80–231. The conclusion is about the
same real Hankel entries whichever replay applies. -/
theorem rank500HybridJetEnclosures
    (h₀ : rank500NegativeJetRange 0 80=true)
    (h₁ : rank500ShortNegativeJetRange 80 152=true) (k : ℕ) (hk : k≤231) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi (15/8192)) -
      (arithmeticWitness500Dyadic.coefficients[767+k]?.getD 0:ℤ)/(2:ℝ)^9512| ≤
      (2:ℝ)^(-6448:ℤ) := by
  by_cases h : k<80
  · exact rank500NegativeJetCheck_encloses hk
      (rank500JetRange_contains rank500NegativeJetCheck h₀ (Nat.zero_le k) (by omega))
  · exact rank500ShortNegativeJetCheck_encloses hk
      (rank500JetRange_contains rank500ShortNegativeJetCheck h₁ (by omega) (by omega))

#print axioms rank500HybridJetEnclosures

end Nuttall
