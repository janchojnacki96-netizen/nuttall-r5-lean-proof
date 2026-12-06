import Nuttall.PointWitnessNegativeJetShifted

namespace Nuttall

open scoped BigOperators

private theorem witness_short_scaled_factorial_envelope {k : ℕ} (hk : k ≤ 231) :
    (k.factorial:ℝ)*(8:ℝ)^k/(256:ℝ)^(k+1) ≤ (2:ℝ)^693 := by
  have H : (k.factorial:ℝ) ≤ (231:ℝ)^k := by
    have H₀ : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    exact H₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show k≤231 by omega)) _)
  have he : 0 ≤ (8:ℝ)^k/(256:ℝ)^k := by positivity
  calc
    _ ≤ (k.factorial:ℝ)*((8:ℝ)^k/(256:ℝ)^k) := by
      rw [pow_succ (256:ℝ) k,← div_div,mul_div_assoc]
      exact div_le_self (by positivity) (by norm_num)
    _ ≤ (231:ℝ)^k*((8:ℝ)^k/(256:ℝ)^k) := mul_le_mul_of_nonneg_right H he
    _ = (231*8/256:ℝ)^k := by rw [div_pow,mul_pow,mul_div_assoc]
    _ ≤ (8:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (8:ℝ)^231 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,← pow_mul]

/-- Cauchy's bound for the scaled negative-index theta jet: once the
first omitted real theta coordinate exceeds the stated cutoff, the
entire omitted sum fits below the supplement's 2^(-P) allowance.
This is not an interval enclosure for the retained terms. -/
theorem norm_witness_short_negativeJet_tail_le {P k N : ℕ} {t : ℝ} (hk : k ≤ 231) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hcut : 3*((P:ℝ)+709)*(7/10:ℝ) ≤ (N:ℝ)^2*Real.pi*Real.exp (4*t)) :
    ‖∑' j : ℕ, auxiliaryWeightedSummand (phiJetPolynomial k) (N+j) t /
        (256:ℝ)^(k+1)‖ ≤ (2:ℝ)^(-(P:ℤ)) := by
  let xBase := Real.pi*Real.exp (4*t)
  let A := (20000:ℝ)*(2:ℝ)^693*Real.exp (-((N:ℝ)^2*xBase)/3)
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
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (witness_short_scaled_factorial_envelope hk)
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
  have hlog : Real.log 2 ≤ 7/10 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hcut' : 3*((P:ℝ)+709)*(7/10:ℝ) ≤ (N:ℝ)^2*xBase := by
    simpa [xBase,mul_assoc] using hcut
  have hex : Real.exp (-((N:ℝ)^2*xBase)/3) ≤ Real.exp ((-(P:ℝ)-709)*Real.log 2) := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤(P:ℝ)+709 by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith only [h,hcut'])
  have hex₂ : Real.exp ((-(P:ℝ)-709)*Real.log 2) = (2:ℝ)^(-(P:ℤ)-709) := by
    rw [← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    congr 1
    ring
  rw [hex₂] at hex
  calc
    _ = ((40000:ℝ)*(2:ℝ)^693)*Real.exp (-((N:ℝ)^2*xBase)/3) := by dsimp [A]; ring
    _ ≤ ((2:ℝ)^709)*(2:ℝ)^(-(P:ℤ)-709) := by
      refine mul_le_mul ?_ hex (by positivity) (by positivity)
      rw [show 709=16+693 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [← zpow_natCast (2:ℝ) 709,← zpow_add₀ (by norm_num : (2:ℝ)≠0)]
      congr 1
      ring

theorem abs_witness_short_negativeJet_truncation{P k N : ℕ} {t : ℝ} (hk : k ≤ 231)
    (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hcut : 3*((P:ℝ)+709)*(7/10:ℝ) ≤ (N:ℝ)^2*Real.pi*Real.exp (4*t)) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi t) -
      (-1:ℝ)^k * (∑ n ∈ Finset.range N,
        auxiliaryWeightedSummand (phiJetPolynomial k) n t / (256:ℝ)^(k+1))| ≤
      (2:ℝ)^(-(P:ℤ)) := by
  let f (n : ℕ) := auxiliaryWeightedSummand (phiJetPolynomial k) n t / (256:ℝ)^(k+1)
  have hs : Summable f :=
    (auxiliaryWeightedSummand_summable (phiJetPolynomial k) t).div_const _
  have htail : |∑' j, f (j+N)| ≤ (2:ℝ)^(-(P:ℤ)) := by
    simpa only [Real.norm_eq_abs, f, add_comm N] using
      norm_witness_short_negativeJet_tail_le hk ht ht' hcut
  have hscale : (256:ℝ)^(-1-(k:ℤ)) = ((256:ℝ)^(k+1))⁻¹ := by
    rw [show -1-(k:ℤ) = -((k+1:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hscale, iteratedDeriv_phi_eq_tsum]
  have hdiv : ((256:ℝ)^(k+1))⁻¹ * (∑' j, auxiliaryWeightedSummand (phiJetPolynomial k) j t)
      = ∑' j, f j := by simp [f,div_eq_mul_inv,tsum_mul_right,mul_comm]
  have H : ((256:ℝ)^(k+1))⁻¹ *
      ((-1:ℝ)^k * (∑' j, auxiliaryWeightedSummand (phiJetPolynomial k) j t)) =
      (-1:ℝ)^k * ∑' j, f j := by rw [← hdiv]; ring
  rw [H, ← mul_sub, ← hs.sum_add_tsum_nat_add N]
  change |(-1:ℝ)^k * ((∑ n ∈ Finset.range N, f n)+(∑' j, f (j+N)) -
    (∑ n ∈ Finset.range N, f n))| ≤ _
  rw [add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact htail

/-- A shorter certified cutoff for the rank-500 replay. It allocates
less than 2^(-7400) to the omitted tail, well below the archive's
2^(-6448) allowance. -/
theorem rank500_negativeJet_short_tail_cutoff (k : ℕ) (hk : k ≤ 231) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi (15/8192)) -
      (-1:ℝ)^k * (∑ n ∈ Finset.range 76,
        auxiliaryWeightedSummand (phiJetPolynomial k) n (15/8192) / (256:ℝ)^(k+1))| ≤
      (2:ℝ)^(-7400:ℤ) := by
  apply abs_witness_short_negativeJet_truncation (P:=7400) (N:=76) hk
    (by norm_num) (by norm_num)
  have h := mul_le_mul (show (3:ℝ) ≤ Real.pi from Real.pi_gt_three.le)
    (Real.one_le_exp (show 0 ≤ (4:ℝ)*(15/8192) by norm_num))
    (by norm_num) Real.pi_pos.le
  calc
    _ ≤ (76:ℝ)^2 * (3*1) := by norm_num
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms rank500_negativeJet_short_tail_cutoff

end Nuttall
