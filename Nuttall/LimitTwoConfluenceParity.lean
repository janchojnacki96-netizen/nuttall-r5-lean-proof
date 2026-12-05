import Mathlib.Data.Nat.Choose.Vandermonde

/-! Sign accounting for the normalized confluent Schur complement in §2. -/

namespace Nuttall.LimitTwo

theorem confluence_choose_two (N k : ℕ) :
    (N+k).choose 2 = N.choose 2 + N*k + k.choose 2 := by
  rw [Nat.add_choose_eq]
  rw [show Finset.antidiagonal 2 = {(0,2), (1,1), (2,0)} by decide]
  simp [Finset.sum_insert, add_comm, add_left_comm]

theorem confluence_sign_parity (N k : ℕ) :
    ((N+k).choose 2 + N.choose 2 + N*k) % 2 = k.choose 2 % 2 := by
  rw [confluence_choose_two]
  omega

#print axioms confluence_choose_two
#print axioms confluence_sign_parity

end Nuttall.LimitTwo
