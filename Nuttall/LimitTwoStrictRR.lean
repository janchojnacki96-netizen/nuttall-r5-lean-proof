import Nuttall.LimitTwoStrictHankel
import Nuttall.ReverseSignRegularity

/-! The strict lower-jet clause of §2 in the repository's RR vocabulary. -/
namespace Nuttall.LimitTwo

theorem triangularSign_eq_kernelMinorSign (p : ℕ) :
    triangularSign p = kernelMinorSign p := by
  rw [triangularSign, kernelMinorSign, Nat.choose_two_right]

/-- Weak RR through r forces strict Hankel signs at every positive point
for p < r and p ≤ m+1. The proof does not assume RH. -/
theorem signed_wronskian_psi_of_reverseSignRegular {m r p : ℕ}
    (hRR : reverseSignRegular (psi m) r) (hpm : p ≤ m+1) (hpr : p < r)
    {t : ℝ} (ht : 0 < t) :
    0 < kernelMinorSign p * wronskian (psi m) p t := by
  have hh (q : ℕ) (hq : 1 ≤ q) (hqr : q ≤ r) :
      weakSampleSign (psi m) (triangularSign q) q := by
    rw [triangularSign_eq_kernelMinorSign]
    exact hRR q hq hqr
  have h := signed_hankel_psi_of_weak_samples hpm hpr ht hh
  simpa only [triangularSign_eq_kernelMinorSign, hankelJet, wronskian] using h

#print axioms signed_wronskian_psi_of_reverseSignRegular

end Nuttall.LimitTwo
