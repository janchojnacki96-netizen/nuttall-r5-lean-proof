import Nuttall.PhiComplexJets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall

open Polynomial

private theorem witness_scaled_factorial_envelope {k : ℕ} (hk : k ≤ 299) :
    (k.factorial:ℝ)*(8:ℝ)^k/(256:ℝ)^(k+1) ≤ (2:ℝ)^1200 := by
  have H : (k.factorial:ℝ) ≤ (300:ℝ)^k := by
    have H₀ : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    exact H₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show k≤300 by omega)) _)
  have he : 0 ≤ (8:ℝ)^k/(256:ℝ)^k := by positivity
  calc
    _ ≤ (k.factorial:ℝ)*((8:ℝ)^k/(256:ℝ)^k) := by
      rw [pow_succ (256:ℝ) k,← div_div,mul_div_assoc]
      exact div_le_self (by positivity) (by norm_num)
    _ ≤ (300:ℝ)^k*((8:ℝ)^k/(256:ℝ)^k) := mul_le_mul_of_nonneg_right H he
    _ = (300*8/256:ℝ)^k := by rw [div_pow,mul_pow,mul_div_assoc]
    _ ≤ (16:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (16:ℝ)^300 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [show (16:ℝ)=(2:ℝ)^4 by norm_num,← pow_mul]

/-- Cauchy's bound for the scaled negative-index theta jet: once the
first omitted real theta coordinate exceeds the stated cutoff, the
entire omitted sum fits below the supplement's 2^(-P) allowance.
This is not an interval enclosure for the retained terms. -/
theorem norm_witness_negativeJet_tail_le {P k N : ℕ} {t : ℝ}
    (hP : 1024 ≤ P) (hk : k ≤ 299) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hcut : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*Real.pi*Real.exp (4*t)) :
    ‖∑' j : ℕ, auxiliaryWeightedSummand (phiJetPolynomial k) (N+j) t /
        (256:ℝ)^(k+1)‖ ≤ (2:ℝ)^(-(P:ℤ)) := by
  let xBase := Real.pi*Real.exp (4*t)
  let A := (20000:ℝ)*(2:ℝ)^1200*Real.exp (-((N:ℝ)^2*xBase)/3)
  have hX : 3 ≤ xBase := by
    dsimp [xBase]
    have he := Real.one_le_exp (show 0≤4*t by positivity)
    have h := mul_le_mul_of_nonneg_left he Real.pi_pos.le
    linarith only [h,Real.pi_gt_three]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ : Real.exp (-1) ≤ (1/2:ℝ) := by
    have H := Real.add_one_le_exp (1:ℝ)
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hbound (j : ℕ) :
      ‖auxiliaryWeightedSummand (phiJetPolynomial k) (N+j) t/(256:ℝ)^(k+1)‖ ≤
        A*(1/2:ℝ)^j := by
    have H : (N:ℝ)^2+(j:ℝ) ≤ ((N+j:ℕ):ℝ)^2 := by
      have Hj : j ≤ j^2 := by
        cases j with
        | zero => simp
        | succ j => nlinarith [Nat.zero_le j]
      have HjR : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Hj
      push_cast
      nlinarith only [HjR,show 0≤(N:ℝ)*(j:ℝ) by positivity]
    have hy : (N:ℝ)^2*xBase+3*(j:ℝ) ≤ ((N+j:ℕ):ℝ)^2*xBase := by
      have h := mul_le_mul_of_nonneg_right H (by linarith : 0≤xBase)
      have h' := mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg j : 0≤(j:ℝ))
      nlinarith only [h,h']
    have hex : Real.exp (-(((N+j:ℕ):ℝ)^2*xBase)/3) ≤
        Real.exp (-((N:ℝ)^2*xBase)/3)*(1/2:ℝ)^j := by
      calc
        _ ≤ Real.exp (-((N:ℝ)^2*xBase)/3+(j:ℝ)*(-1)) :=
          Real.exp_le_exp.mpr (by linarith only [hy])
        _ = Real.exp (-((N:ℝ)^2*xBase)/3)*(Real.exp (-1))^j := by
          rw [Real.exp_add,Real.exp_nat_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hρ _) (Real.exp_pos _).le
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0≤(256:ℝ)^(k+1))]
    refine (div_le_div_of_nonneg_right (phiJetSummand_norm_le (N+j) k ht') (by positivity)).trans ?_
    have hrew : -((↑(N+j):ℝ)^2*Real.pi*Real.exp (4*t))/3 =
        -((↑(N+j):ℝ)^2*xBase)/3 := by dsimp [xBase]; ring
    rw [hrew]
    calc
      _ = 20000*((k.factorial:ℝ)*(8:ℝ)^k/(256:ℝ)^(k+1)) *
          Real.exp (-(((N+j:ℕ):ℝ)^2*xBase)/3) := by
        simp only [div_eq_mul_inv, ← inv_pow, show (1/8:ℝ)⁻¹ = 8 by norm_num]
        ring
      _ ≤ _ := by
        dsimp [A]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (witness_scaled_factorial_envelope hk)
          (by norm_num)) hex (by positivity) (by positivity)).trans_eq ?_
        ring
  have hG := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)).mul_left A
  have hS : HasSum (fun j : ℕ => A*(1/2:ℝ)^j) (A*2) := by
    have H := hG.hasSum
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)] at H
    simpa only [show (1-(1/2:ℝ))⁻¹ = 2 by norm_num] using H
  refine (tsum_of_norm_bounded hS hbound).trans ?_
  have hlog : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hPR : 1024 ≤ (P:ℝ) := by exact_mod_cast hP
  have hcut' : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*xBase := by simpa [xBase,mul_assoc] using hcut
  have hex : Real.exp (-((N:ℝ)^2*xBase)/3) ≤ Real.exp ((-(P:ℝ)-1216)*Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤(P:ℝ)+1216 by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith only [h,hcut',hPR])
  have hex₂ : Real.exp ((-(P:ℝ)-1216)*Real.log 2) = (2:ℝ)^(-(P:ℤ)-1216) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    congr 1
    ring
  rw [hex₂] at hex
  calc
    _ = ((40000:ℝ)*(2:ℝ)^1200)*Real.exp (-((N:ℝ)^2*xBase)/3) := by dsimp [A]; ring
    _ ≤ ((2:ℝ)^1216)*(2:ℝ)^(-(P:ℤ)-1216) := by
      refine mul_le_mul ?_ hex (by positivity) (by positivity)
      rw [show 1216=16+1200 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [← zpow_natCast (2:ℝ) 1216,← zpow_add₀ (by norm_num : (2:ℝ)≠0)]
      congr 1
      ring

#print axioms norm_witness_negativeJet_tail_le

end Nuttall
