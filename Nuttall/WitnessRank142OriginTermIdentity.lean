import Nuttall.WitnessRank142FoldedSampleBudget

namespace Nuttall

open scoped BigOperators

/-- The nonperiodized real integrand sampled on the positive half mesh. -/
noncomputable def rank142CentralOriginSample (phi : ℝ → ℝ) (s j : ℕ) : ℝ :=
  phi ((j:ℝ)*(6/32768)) * (((256:ℝ)*((j:ℝ)*(6/32768)))^s/(s.factorial:ℝ))

/-- The same terms in the normalization of the native arithmetic.
The central sample has half weight, with the convention 0^0=1. -/
noncomputable def rank142OriginFoldedTerm (phi : ℝ → ℝ) (W : ℕ → ℝ) (s j : ℕ) : ℝ :=
  let M := (6/32768:ℝ)*phi ((j:ℝ)*(6/32768))
  if j=0 then (if s=0 then M/2 else 0)
  else (if s%2=0 then M else M*W j) * (((3*(j:ℝ))/64)^s/(s.factorial:ℝ))

theorem rank142_origin_folded_term_sum (phi : ℝ → ℝ) (W : ℕ → ℝ) (s n : ℕ) :
    (3/32768:ℝ)*rank142CentralOriginSample phi s 0 +
      (∑ j ∈ Finset.range n, 2*(3/32768:ℝ)*
        (if s%2=0 then rank142CentralOriginSample phi s (j+1)
          else W (j+1)*rank142CentralOriginSample phi s (j+1))) =
    ∑ j ∈ Finset.range (n+1), rank142OriginFoldedTerm phi W s j := by
  have h0 : (3/32768:ℝ)*rank142CentralOriginSample phi s 0 =
      rank142OriginFoldedTerm phi W s 0 := by
    by_cases hs : s=0
    · subst s; norm_num [rank142CentralOriginSample,rank142OriginFoldedTerm] <;> ring
    · simp [rank142CentralOriginSample,rank142OriginFoldedTerm,hs,zero_pow hs]
  have hrest :
      (∑ j ∈ Finset.range n, 2*(3/32768:ℝ)*
        (if s%2=0 then rank142CentralOriginSample phi s (j+1)
          else W (j+1)*rank142CentralOriginSample phi s (j+1))) =
      ∑ j ∈ Finset.range n, rank142OriginFoldedTerm phi W s (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj : j+1 ≠ 0 := by omega
    have H (t : ℝ) : (256:ℝ)*(t*(6/32768)) = 3*t/64 := by ring
    simp only [rank142CentralOriginSample,rank142OriginFoldedTerm,hj,if_false,H]
    by_cases hs : s%2=0 <;> simp only [hs,if_true,if_false] <;> ring
  rw [h0,hrest,Finset.sum_range_succ']
  ac_rfl

#print axioms rank142_origin_folded_term_sum

end Nuttall
