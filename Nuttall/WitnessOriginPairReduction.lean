import Nuttall.FourierNaturalIndexPairs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- Pair the positive and negative nodes of a real half-period rule.
Even moments retain the uniform part of the node weight; odd moments
retain its antisymmetric part. The Nyquist node remains explicit. -/
theorem witnessOrigin_pair_quadrature (m : ℕ) (hm : 0<m) (A : ℝ)
    (F W : ℕ → ℝ) (s : ℕ)
    (hF : ∀ j, 0<j → j<m → F (2*m-j) = if s%2=0 then F j else -F j)
    (hW : ∀ j, 0<j → j<m → W (2*m-j) = -W j) (h0 : W 0=0) :
    (∑ j ∈ Finset.range (2*m), A*(1+W j)*F j) =
      A*F 0 + A*(1+W m)*F m +
        ∑ j ∈ Finset.range (m-1), 2*A*(if s%2=0 then F (j+1) else W (j+1)*F (j+1)) := by
  rw [sum_circular_index_pairs m hm, h0, add_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j+1<m := by have H := Finset.mem_range.mp hj; omega
  rw [hF (j+1) (by omega) hjm, hW (j+1) (by omega) hjm]
  split <;> ring

#print axioms witnessOrigin_pair_quadrature

end Nuttall
