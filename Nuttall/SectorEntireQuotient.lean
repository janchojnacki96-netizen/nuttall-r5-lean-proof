import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall

open Complex MeromorphicAt Set

/-- Two entire functions with matching finite local orders have a
zero-free entire quotient after filling the removable punctures.
It agrees with the ordinary quotient wherever the denominator is nonzero. -/
theorem exists_zero_free_entire_quotient_of_equal_orders
    {f p : ℂ → ℂ} (hf : Differentiable ℂ f) (hp : Differentiable ℂ p)
    (hOrd : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt p z)
    (hFin : ∀ z, meromorphicOrderAt p z ≠ ⊤) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, q z≠0) ∧
      (∀ z, p z≠0 → q z=f z/p z) := by
  let F : ℂ → ℂ := f/p
  let q := toMeromorphicNFOn F univ
  have hm : MeromorphicOn F univ := fun z _ => (hf.analyticAt z).meromorphicAt.div (hp.analyticAt z).meromorphicAt
  have hfOrd (z : ℂ) : meromorphicOrderAt F z=0 := by
    change meromorphicOrderAt (f/p) z=0
    rw [meromorphicOrderAt_div (hf.analyticAt z).meromorphicAt (hp.analyticAt z).meromorphicAt,hOrd z]
    cases h : meromorphicOrderAt p z with
    | top => exact False.elim (hFin z h)
    | coe n => simp
  have hqOrd (z : ℂ) : meromorphicOrderAt q z=0 := by
    rw [show q=toMeromorphicNFOn F univ from rfl,meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ z)]
    exact hfOrd z
  have hqNF : MeromorphicNFOn q univ := meromorphicNFOn_toMeromorphicNFOn F univ
  have hqA (z : ℂ) : AnalyticAt ℂ q z :=
    (hqNF (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (le_of_eq (hqOrd z).symm)
  refine ⟨q,fun z => (hqA z).differentiableAt,?_ ,?_⟩
  · intro z
    exact (hqNF (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hqOrd z)
  · intro z hz
    have ha : AnalyticAt ℂ F z := (hf.analyticAt z).div (hp.analyticAt z) hz
    have he : toMeromorphicNFAt F z = F := toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt
    change toMeromorphicNFOn F univ z = F z
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm (mem_univ z),he]

#print axioms exists_zero_free_entire_quotient_of_equal_orders

end Nuttall
