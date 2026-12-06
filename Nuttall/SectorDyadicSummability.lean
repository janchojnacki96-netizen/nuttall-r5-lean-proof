import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Nuttall

open scoped BigOperators

/-- If the finite shells have a summable envelope for (cardinality ×
largest coefficient), all the nonnegative coefficients are summable.
No monotonicity of the enumeration of the elements is needed. -/
theorem summable_of_finite_shell_envelope {α : Type*} (shell : α → ℕ)
    [F : ∀ j, Fintype {a : α // shell a=j}]
    (b : α → ℝ) (hb : ∀ a, 0≤b a)
    (w C : ℕ → ℝ) (hw₀ : ∀ j, 0≤w j) (hw : ∀ a, b a≤w (shell a))
    (hC : ∀ j, (Fintype.card {a : α // shell a=j}:ℝ)≤C j)
    (hs : Summable (fun j => C j*w j)) :
    Summable b := by
  let S := fun j : ℕ => {a : α | shell a=j}
  letI (j : ℕ) : Fintype (S j) := F j
  have hpart : ∀ a : α, ∃! j, a∈S j := by
    intro a
    exact ⟨shell a,rfl,fun _ h => h.symm⟩
  apply (summable_partition (s:=S) hb hpart).mpr
  refine ⟨fun _ => Summable.of_finite,?_⟩
  apply hs.of_norm_bounded
  intro j
  have H (a : S j) : b a≤w j := by
    have ha : shell (a:α)=j := a.property
    simpa only [ha] using hw a
  have H' : (0:ℝ)≤∑' a : S j,b a := tsum_nonneg fun a => hb a
  have hzero : (Fintype.card (S j):ℝ)*w j ≤ C j*w j :=
    mul_le_mul_of_nonneg_right (hC j) (hw₀ j)
  rw [Real.norm_of_nonneg H',tsum_fintype]
  calc
    _ ≤ ∑ _a : S j,w j := Finset.sum_le_sum fun a _ => H a
    _ = (Fintype.card (S j):ℝ)*w j := by simp
    _ ≤ _ := hzero

/-- Ratio 8/16 is one half. This is the geometric summation step
for a zero count of order 3/4 in the squared variable. -/
theorem summable_of_sixteen_shell_eight_count {α : Type*} (shell : α → ℕ)
    [∀ j, Fintype {a : α // shell a=j}]
    (b : α → ℝ) (hb : ∀ a, 0≤b a) {A C : ℝ} (hA : 0≤A)
    (hw : ∀ a, b a≤A*((1:ℝ)/16)^(shell a))
    (hC : ∀ j, (Fintype.card {a : α // shell a=j}:ℝ)≤C*8^j) :
    Summable b := by
  refine summable_of_finite_shell_envelope shell b hb
    (fun j => A*((1:ℝ)/16)^j) (fun j => C*8^j) (fun _ => by positivity) hw hC ?_
  have h (j : ℕ) : (C*8^j)*(A*((1:ℝ)/16)^j) = (C*A)*((1:ℝ)/2)^j := by
    calc
      _ = (C*A) * ((8:ℝ)^j * ((1:ℝ)/16)^j) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  simp only [h]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2<1)).mul_left (C*A)

#print axioms summable_of_finite_shell_envelope
#print axioms summable_of_sixteen_shell_eight_count

end Nuttall
