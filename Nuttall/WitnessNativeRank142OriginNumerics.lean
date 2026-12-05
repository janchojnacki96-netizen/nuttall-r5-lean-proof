import Nuttall.WitnessNativeOriginUniformBound
import Nuttall.WitnessNativeNodeRoundHeadroom

namespace Nuttall

open scoped BigOperators

private abbrev D : ℤ := (2:ℤ)^5000
private abbrev R : ℝ := (2:ℝ)^5000

/-- This certifies the discrete arithmetic budget assuming the already
specified bounds for sample proposals and ideal sine weights. The
continuous-moment quadrature comparison is a separate theorem. -/
theorem rank142_origin_arithmetic_error (mass weight : Array ℤ)
    (M W : ℕ → ℝ)
    (hm : ∀ j < 16384, |((mass[j]?.getD 0:ℤ):ℝ)/R-M j| ≤ 1024/R)
    (hw : ∀ j < 16384, |((weight[j]?.getD 0:ℤ):ℝ)/R-W j| ≤ 42*(2:ℝ)^45/R)
    (hM : ∀ j < 16384, |((mass[j]?.getD 0:ℤ):ℝ)/R| ≤ 1)
    (hW : ∀ j < 16384, |W j| ≤ 65536) (s : ℕ) (hs : s<196) :
    let G (j : ℕ) :=
      if j=0 then (if s=0 then M j/2 else 0)
      else (if s%2=0 then M j else M j*W j) *
        (((3*(j:ℝ))/64)^s/(s.factorial:ℝ))
    |(((witnessNativeOriginVector D 64 32768 196 mass weight)[s]?.getD 0:ℤ):ℝ)/R -
        ∑ j ∈ Finset.range 16384, G j| ≤ (2:ℝ)^66/R*Real.exp 832 := by
  let G (j : ℕ) :=
    if j=0 then (if s=0 then M j/2 else 0)
    else (if s%2=0 then M j else M j*W j) *
      (((3*(j:ℝ))/64)^s/(s.factorial:ℝ))
  have hd : 0 < D := by positivity
  have hr : 0 < R := by positivity
  have hcast : ((D:ℤ):ℝ) = R := by simp
  have hpoint j (h : j ∈ Finset.range (32768/2)) :
      |(witnessNativeOriginNode D 64 (mass[j]?.getD 0) (weight[j]?.getD 0) j s:ℝ) /
          (D:ℝ) - G j| ≤ (2:ℝ)^52/R*Real.exp 832 := by
    have hj : j<16384 := Finset.mem_range.mp h
    have hmass := hm j hj
    have hweight := hw j hj
    have hbound := hM j hj
    rw [← hcast] at hmass hweight hbound
    by_cases h0 : j=0
    · subst j
      simp only [G, ite_true]
      refine (witnessNativeOriginNode_zero_error hd hmass s).trans ?_
      rw [hcast]
      have hsmall : 1/R+(1024/R)/2 ≤ (2:ℝ)^52/R := by
        rw [show (1024/R)/2 = 512/R by ring, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hr.le
      exact hsmall.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by norm_num)))
    · simp only [G, ite_eq_right h0]
      refine witnessNativeOriginNode_uniform_error hd (by decide : (0:ℤ)<64) h0
        hmass hweight hbound (hW j hj) ?_ ?_ ?_ s
      · rw [hcast]
        exact div_le_div_of_nonneg_right (by norm_num) hr.le
      · rw [hcast]
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hr.le
      · have hjr : (j:ℝ)<16384 := by exact_mod_cast hj
        norm_num
        linarith
  have H := witnessNativeOriginVector_uniform_error mass weight hs G _ hpoint
  rw [hcast] at H
  change |(((witnessNativeOriginVector D 64 32768 196 mass weight)[s]?.getD 0:ℤ):ℝ)/R -
        ∑ j ∈ Finset.range 16384, G j| ≤ _
  refine H.trans ?_
  norm_num only [show (32768/2:ℕ) = 16384 by decide, Nat.cast_ofNat]
  conv_lhs => rw [← mul_assoc, ← mul_div_assoc]
  have hnum : (16384:ℝ) * 4503599627370496 = 73786976294838206464 := by norm_num
  rw [hnum]

#print axioms rank142_origin_arithmetic_error

end Nuttall
