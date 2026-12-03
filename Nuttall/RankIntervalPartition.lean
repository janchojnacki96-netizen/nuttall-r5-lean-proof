import Init.Omega

namespace Nuttall

/-- The proved and outstanding rank bands in the proof of Theorem 4.1
partition all positive integers. This lemma certifies only coverage. -/
theorem rank_partition_for_two_mul {r : Nat} (hr : 1 ≤ r) :
    r ≤ 18 ∨ (19 ≤ r ∧ r ≤ 32) ∨ (33 ≤ r ∧ r ≤ 38) ∨
      (39 ≤ r ∧ r ≤ 311) ∨ 312 ≤ r := by omega

/-- Discharge positive ranks by the five independent proof obligations. -/
theorem positive_rank_cases (P : Nat → Prop)
    (a : ∀ r, 1 ≤ r → r ≤ 18 → P r)
    (b : ∀ r, 19 ≤ r → r ≤ 32 → P r)
    (c : ∀ r, 33 ≤ r → r ≤ 38 → P r)
    (d : ∀ r, 39 ≤ r → r ≤ 311 → P r)
    (e : ∀ r, 312 ≤ r → P r)
    (r : Nat) (hr : 1 ≤ r) : P r := by
  rcases rank_partition_for_two_mul hr with h | h | h | h | h
  · exact a r hr h
  · exact b r h.1 h.2
  · exact c r h.1 h.2
  · exact d r h.1 h.2
  · exact e r h

#print axioms positive_rank_cases

end Nuttall
