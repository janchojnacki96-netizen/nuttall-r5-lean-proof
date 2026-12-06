import Nuttall.FourierPeriodizationImages
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Nuttall

/-- Uniform error at a sample after replacing the full periodization
by its central term. Both half-period endpoints are included. -/
theorem norm_periodization_sub_center_le
    (f : ℝ → ℂ) {T x C : ℝ}
    (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ T/2) (hC : 0 ≤ C)
    (hf : ∀ u : ℝ, T/2 ≤ |u| → ‖f u‖ ≤ C*Real.exp (-|u|)) :
    ‖(∑' n : ℤ, f (x+(n:ℝ)*T)) - f x‖ ≤
      2*(C*Real.exp (-T/2))/(1-Real.exp (-T)) := by
  let g (x : ℝ) := ∑' n : ℤ, f (x+(n:ℝ)*T)
  change ‖g x - f x‖ ≤ _
  obtain ⟨hp,hm,h⟩ := periodization_exterior_images_bound f hT hx hx' hC hf
  let a (n : ℤ) := f (x+(n:ℝ)*T)
  have hpos : Summable (fun n : ℕ => a (n:ℤ)) := by
    apply (summable_nat_add_iff (k:=1)).mp
    simpa [a] using hp
  have hneg : Summable (fun n : ℕ => a (-(n+1))) := by
    convert hm using 1
    funext n
    simp only [a,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
    congr 1
    ring
  have hpos' : (∑' n : ℕ, a (n:ℤ)) =
      f x + ∑' n : ℕ, f (x+((n:ℝ)+1)*T) := by
    simpa [a] using (hpos.sum_add_tsum_nat_add 1).symm
  have hneg' : (∑' n : ℕ, a (-(n+1))) =
      ∑' n : ℕ, f (x-((n:ℝ)+1)*T) := by
    apply tsum_congr
    intro n
    simp only [a,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
    congr 1
    ring
  have he : g x = f x + (∑' n : ℕ, f (x+((n:ℝ)+1)*T)) +
        (∑' n : ℕ, f (x-((n:ℝ)+1)*T)) := by
    change ∑' n : ℤ, a n = _
    rw [tsum_of_nat_of_neg_add_one hpos hneg,hpos',hneg']
  rw [he, show f x + (∑' n : ℕ, f (x+((n:ℝ)+1)*T)) +
    (∑' n : ℕ, f (x-((n:ℝ)+1)*T)) - f x =
    (∑' n : ℕ, f (x+((n:ℝ)+1)*T)) +
      (∑' n : ℕ, f (x-((n:ℝ)+1)*T)) by ring]
  exact h

#print axioms norm_periodization_sub_center_le

end Nuttall
