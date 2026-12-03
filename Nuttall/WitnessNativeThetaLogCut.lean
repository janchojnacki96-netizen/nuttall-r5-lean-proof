import W5.FixedPointIntervalMultiplication
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Nuttall

open W5

/-- An exact alternative stopping test: compare the lower bound for
X(k+1)^2 against (2p+40) times the rational upper bound for log 2.
No Gaussian value smaller than working precision is represented. -/
def witnessNativeThetaLogCut (D : ℤ) (p k : ℕ) (X : FixedIntInterval) : Bool :=
  decide (6931471808*((2*p+40:ℕ):ℤ)*D ≤
    10000000000*X.lo*(((k+1:ℕ):ℤ)^2))

theorem witnessNativeThetaLogCut_sound {D : ℤ} (hD : 0 < D) {p k : ℕ}
    {B : FixedIntInterval} {X : ℝ} (hX : (B.asQInterval D).ContainsReal X)
    (h : witnessNativeThetaLogCut D p k B = true) :
    Real.exp (-X*((k+1:ℕ):ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40) := by
  let m := 2*p+40
  let w : ℝ := ((k+1:ℕ):ℝ)^2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hL : (B.lo:ℝ)/(D:ℝ) ≤ X := by
    simpa only [FixedIntInterval.asQInterval,Rat.cast_div,Rat.cast_intCast] using hX.1
  have hM : (6931471808:ℝ)*(m:ℝ)*(D:ℝ) ≤ 10000000000*(B.lo:ℝ)*w := by
    have H : (6931471808:ℤ)*(m:ℤ)*D ≤ 10000000000*B.lo*(((k+1:ℕ):ℤ)^2) :=
      of_decide_eq_true h
    dsimp [w]
    exact_mod_cast H
  have H0 : (6931471808:ℝ)*(m:ℝ) ≤ 10000000000*X*w := by
    refine le_of_mul_le_mul_right ?_ hDr
    calc
      _ ≤ 10000000000*(B.lo:ℝ)*w := hM
      _ ≤ 10000000000*(X*(D:ℝ))*w :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((div_le_iff₀ hDr).mp hL) (by norm_num)) hw
      _ = _ := by ring
  have hlog : Real.log 2 ≤ (6931471808:ℝ)/10000000000 := by
    have E : (0.6931471808:ℝ) = (6931471808:ℝ)/10000000000 := by norm_num
    exact Real.log_two_lt_d9.le.trans_eq E
  have hprod := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) m)
  have he : -X*w ≤ -((m:ℝ)*Real.log 2) := by linarith only [H0,hprod]
  have hv : Real.exp (-((m:ℝ)*Real.log 2)) = (2:ℝ)^(-(m:ℤ)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
      zpow_neg,zpow_natCast]
  rw [show -2*(p:ℤ)-40 = -(m:ℤ) by dsimp [m]; push_cast; ring,← hv]
  exact Real.exp_le_exp.mpr (by simpa only [neg_mul] using he)

#print axioms witnessNativeThetaLogCut_sound

end Nuttall
