import Nuttall.MomentSchurPhase

namespace Nuttall

open scoped BigOperators

/-- The weighted law need not be a product after conditioning. One
weight-preserving swap for each pair suffices for orthogonality. -/
theorem finite_phase_cross_zero_of_swaps {α ι : Type*}
    (s : Finset α) (t : Finset ι) (w : α → ℝ) (d : ι → α → ℝ)
    (angle : ι → ℝ) (swap : ι → α ≃ α)
    (hs : ∀ i ∈ t, ∀ a, a ∈ s ↔ swap i a ∈ s)
    (hw : ∀ i ∈ t, ∀ a ∈ s, w (swap i a)=w a)
    (hneg : ∀ i ∈ t, ∀ a ∈ s, d i (swap i a) = -d i a)
    (hfix : ∀ i ∈ t, ∀ j ∈ t, i≠j → ∀ a ∈ s, d j (swap i a)=d j a) :
    ∀ i ∈ t, ∀ j ∈ t, i≠j →
      (∑ a ∈ s, w a*(angle i*d i a)*(angle j*d j a))=0 := by
  intro i hi j hj hij
  have H := finite_weighted_odd_sum_eq_zero s w
    (fun a => (angle i*d i a)*(angle j*d j a)) (swap i) (hs i hi) (hw i hi) (by
      intro a ha
      rw [hneg i hi a ha,hfix i hi j hj hij a ha]
      ring)
  simpa only [mul_assoc] using H

#print axioms finite_phase_cross_zero_of_swaps

end Nuttall
