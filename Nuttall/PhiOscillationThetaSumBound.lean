import Nuttall.PhiOscillationThetaTailSum
import Nuttall.PhiOscillationThetaIndexCount

namespace Nuttall

open Set

/-- Sum uniform bounds in the bounded-parameter part and the exponentially
decaying high-parameter part of the theta series. -/
theorem exists_phiOscillation_theta_sum_le {lo hi β aHi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n a L M : ℝ}, 1 ≤ n → lo ≤ a → a ≤ hi → 0 ≤ L → 0 ≤ M →
      ∀ {k : ℕ}, k ≠ 0 → ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) →
      let Aj (j : ℕ) := a*((j:ℝ)/n)^2
      (∀ j, Aj j ≤ aHi → g j ≤ L) →
      (∀ j, aHi < Aj j → g j ≤ M*((1+Aj j)^2*Real.exp (-(k:ℝ)*β*(Aj j-aHi)))) →
      Summable g ∧ (∑' j : ℕ, g j) ≤ C*n*(L+M) := by
  obtain ⟨B,hB,hBsum⟩ := exists_phiOscillation_high_tsum_le (aHi := aHi) hlo hhi hβ
  let A := Real.sqrt (aHi/lo)+2
  let C := max A B
  have hC : 0 < C := hB.trans_le (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro n a L M hn ha ha' hL hM k hk g hg
  intro Aj hglo hghi
  let S := {j : ℕ | Aj j ≤ aHi}
  let gl (j : ℕ) := if j ∈ S then L else 0
  let gh (j : ℕ) := if aHi ≤ Aj j then (1+Aj j)^2*Real.exp (-(k:ℝ)*β*(Aj j-aHi)) else 0
  have hcount := phiOscillation_bounded_index_count (A := aHi) hlo hn ha
  have hSf : S.Finite := hcount.1
  have hSc : (S.ncard:ℝ) ≤ A*n := hcount.2
  have hS0 (j : ℕ) (hj : j ∉ hSf.toFinset) : gl j = 0 := by
    rw [Set.Finite.mem_toFinset] at hj
    simp [gl, hj]
  have hgl : Summable gl := summable_of_ne_finset_zero hS0
  have hlsum : (∑' j : ℕ, gl j) ≤ L*(A*n) := by
    have ht : (∑' j : ℕ, gl j) = (S.ncard:ℝ)*L := by
      rw [tsum_eq_sum hS0, Set.ncard_eq_toFinset_card S hSf]
      have he (j : ℕ) (hj : j ∈ hSf.toFinset) : gl j = L := by
        rw [Set.Finite.mem_toFinset] at hj
        simp [gl, hj]
      rw [Finset.sum_congr rfl he]
      simp [mul_comm]
    rw [ht, mul_comm]
    exact mul_le_mul_of_nonneg_left hSc hL
  obtain ⟨hh,hhb⟩ := hBsum n a hn ha ha' k hk
  change Summable gh at hh
  change (∑' j : ℕ, gh j) ≤ B*n at hhb
  have hgh0 (j : ℕ) : 0 ≤ gh j := by unfold gh; split <;> positivity
  have hmajor (j : ℕ) : g j ≤ gl j + M*gh j := by
    by_cases hj : Aj j ≤ aHi
    · have hj' : j ∈ S := hj
      have hh0 := mul_nonneg hM (hgh0 j)
      exact (hglo j hj).trans (by simpa [gl,hj'] using (show L ≤ L+M*gh j from le_add_of_nonneg_right hh0))
    · have hh' : aHi < Aj j := lt_of_not_ge hj
      have hj' : j ∉ S := hj
      simpa [gl,gh,hj',hh'.le] using hghi j hh'
  have hbound := hgl.add (hh.mul_left M)
  have hgs := Summable.of_nonneg_of_le hg hmajor hbound
  refine ⟨hgs,(hgs.tsum_le_tsum hmajor hbound).trans ?_⟩
  rw [hgl.tsum_add (hh.mul_left M), tsum_mul_left]
  have h1 : L*(A*n) ≤ L*(C*n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hL
  have h2 : M*(B*n) ≤ M*(C*n) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hM
  have he := add_le_add (hlsum.trans h1) ((mul_le_mul_of_nonneg_left hhb hM).trans h2)
  exact he.trans_eq (by ring)

#print axioms exists_phiOscillation_theta_sum_le

end Nuttall
