import Nuttall.SectorNormalizedProductIdentity
import Nuttall.SectorProductZeroOrders
import Nuttall.SectorProductRatioGrowth

namespace Nuttall

open Complex MeromorphicAt
open scoped BigOperators

/-- A constructive genus-zero product criterion on a geometric scale.
Every root is supplied with its exact finite analytic multiplicity.
The theorem uses the separated-circle argument, not an external
Hadamard factorization hypothesis. -/
theorem entire_eq_canonical_product_of_geometric_counts {ι : Type*} [DecidableEq ι]
    (w : ι → ℂ) (f : ℂ → ℂ) (S : ℕ → Finset ι) (fiber : ℂ → Finset ι)
    {A C : ℝ} (hA : 0≤A) (hC : 0≤C)
    (hf : Differentiable ℂ f) (hf₀ : f 0=1)
    (hne : ∀ i,w i≠0) (hs : Summable (fun i => ‖(w i)⁻¹‖))
    (hfib : ∀ a i,i∈fiber a ↔ w i=a)
    (hOrd : ∀ a, analyticOrderAt f a = (fiber a).card)
    (hmem : ∀ n i, i∈S n ↔ ‖w i‖≤(16:ℝ)^(n+1))
    (hcard : ∀ n, ((S n).card:ℝ)≤C*8^n)
    (hGrow : ∀ n z, ‖z‖≤2*(16:ℝ)^n → ‖f z‖≤Real.exp (A*8^n)) :
    f = fun z : ℂ => ∏' i,(1-z/w i) := by
  let P : ℂ → ℂ := fun z => ∏' i,(1-z/w i)
  have he (z : ℂ) (i : ι) : 1+(-(w i)⁻¹)*z = 1-z/w i := by
    rw [div_eq_mul_inv]
    ring
  have hc : Summable (fun i => ‖(-(w i)⁻¹:ℂ)‖) := by simpa only [norm_neg] using hs
  have hp : Differentiable ℂ P := by
    simpa only [P,he] using differentiable_tprod_linear_of_summable_norm
      (fun i => -(w i)⁻¹) hc
  have hp₀ : P 0=1 := by simp [P]
  have hPOrd (a : ℂ) : analyticOrderAt P a = (fiber a).card :=
    analyticOrderAt_tprod_linear_eq_tagCard w hne hs a (fiber a) (hfib a)
  change f=P
  apply eq_of_normalized_entire_equal_orders_ratio_bound hf hp hf₀ hp₀
  · intro a
    rw [(hf.analyticAt a).meromorphicOrderAt_eq,(hp.analyticAt a).meromorphicOrderAt_eq,
      hOrd a,hPOrd a]
  · intro a
    rw [(hp.analyticAt a).meromorphicOrderAt_eq,hPOrd a,ENat.map_natCast]
    exact WithTop.coe_ne_top
  · exact sublinear_ratio_on_circles_of_geometric_counts w f S hA hC hne hs hmem hcard hGrow

#print axioms entire_eq_canonical_product_of_geometric_counts

end Nuttall
