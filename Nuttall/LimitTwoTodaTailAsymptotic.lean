import Nuttall.LimitTwoTodaFullMassCurvature

/-! A uniform superexponential bound for the exact joint relative
errors in the first-mode Toda tail. -/
namespace Nuttall.LimitTwo
open Filter Set MeasureTheory
open scoped Topology

private theorem pow_le_exp_mul' {x : ℝ} (hx : 0 < x) (k : ℕ) : x^k ≤ Real.exp ((k:ℝ)*x) := by
  calc
    x^k = Real.exp ((k:ℝ)*Real.log x) := by rw [Real.exp_nat_mul,Real.exp_log hx]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hx).trans (by linarith)) (by positivity))

/-- The three relative tail errors at the physical cutoff B=log q
share a bound exp(−q⁴). Powers and factorials cost only exp(O(q³))
in this intentionally non-sharp estimate. -/
theorem eventually_todaRelativeDerivativeEnvelope_superexp (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (p n : ℕ), 0 < p → p ≤ q+1 → n ≤ 2*q →
      ∀ t ≤ T, todaRelativeDerivativeEnvelope p n (Real.log q) t ≤ Real.exp (-(q:ℝ)^4) := by
  let X₀ := Real.pi*Real.exp (4*T)
  let C := 200+2*X₀*Real.exp 8
  have hCast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (16:ℕ),hCast.eventually (eventually_ge_atTop C)]
    with q hq hC p n hp hpq hn t ht
  let Q : ℝ := q
  let X := Real.pi*Real.exp (4*t)
  let D := (n:ℝ)+6+10*p
  let P := (p:ℝ)*((n:ℝ)+1)
  let U := Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi)
  let J := Real.exp (-(3/4)*(Real.pi*Real.exp (4*Real.log Q)))/(3*(Real.pi*Real.exp (4*Real.log Q)))
  have hQ : 16 ≤ Q := by unfold Q; exact_mod_cast hq
  have hQ₀ : 0 < Q := by linarith only [hQ]
  have hQ1 : 1 ≤ Q := by linarith only [hQ]
  have hQ2 : Q ≤ Q^2 := by simpa only [one_mul,pow_two] using
    mul_le_mul_of_nonneg_right hQ1 hQ₀.le
  have hQ3 : Q^2 ≤ Q^3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg Q) hQ1
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp
  have hpQ : (p:ℝ) ≤ 2*Q := by unfold Q; exact_mod_cast (show p ≤ 2*q by omega)
  have hp1 : ((p:ℝ)+1) ≤ 2*Q := by
    unfold Q
    have H : (((p+1:ℕ):ℝ)) ≤ 2*(q:ℝ) := by exact_mod_cast (show p+1 ≤ 2*q by omega)
    simpa only [Nat.cast_add,Nat.cast_one] using H
  have hnQ : (n:ℝ) ≤ 2*Q := by unfold Q; exact_mod_cast hn
  have hn1 : ((n:ℝ)+1) ≤ 3*Q := by linarith only [hnQ,hQ]
  have hD : 0 ≤ D := by unfold D; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hDq : D ≤ 13*Q := by
    have H : (p:ℝ) ≤ Q+1 := by unfold Q; exact_mod_cast hpq
    unfold D
    linarith only [H,hnQ,hQ]
  have hPq : P ≤ 6*Q^2 := by
    unfold P
    calc
      _ ≤ (2*Q)*(3*Q) := mul_le_mul hpQ hn1 (by positivity) (by positivity)
      _ = _ := by ring
  have hU : 0 < U := by unfold U; positivity
  have hUq : U ≤ Real.exp (43*Q^2) := by
    unfold U
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    refine (Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_right (by positivity)
      (by linarith [Real.pi_gt_three]))
    have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < 1+D by positivity)) hD
    have HH := pow_le_pow_left₀ hD hDq 2
    nlinarith only [H,HH,Real.pi_pos,sq_nonneg Q]
  have hUq' : U^(p-1) ≤ Real.exp (43*Q^3) := by
    have H : (((p-1:ℕ):ℝ)) ≤ Q := by unfold Q; exact_mod_cast (show p-1 ≤ q by omega)
    refine (pow_le_pow_left₀ hU.le hUq _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0 ≤ 43*Q^2 by positivity)]
  have hJ : 0 < J := by unfold J; positivity
  have hJq : J ≤ Real.exp (-2*Q^4) := by
    unfold J
    have E : Real.exp (4*Real.log Q) = Q^4 := by
      rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hQ₀]
    rw [E]
    have hPow : 1 ≤ Q^4 := one_le_pow₀ hQ1
    have hden : 1 ≤ 3*(Real.pi*Q^4) := by
      nlinarith only [mul_le_mul_of_nonneg_left hPow Real.pi_pos.le,Real.pi_gt_three]
    have H : -(3/4)*(Real.pi*Q^4) ≤ -2*Q^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (pow_nonneg hQ₀.le 4), pow_nonneg hQ₀.le 4]
    exact (div_le_self (by positivity) hden).trans (Real.exp_le_exp.mpr H)
  have hA : (1+P)^2 ≤ Real.exp (14*Q^2) := by
    refine (pow_le_exp_mul' (show 0 < 1+P by positivity) 2).trans ?_
    apply Real.exp_le_exp.mpr
    change (2:ℝ)*(1+P) ≤ 14*Q^2
    nlinarith only [hPq,hQ2,hQ]
  have hBv : (p:ℝ) ≤ Real.exp (2*Q) := hpQ.trans (by linarith [Real.add_one_le_exp (2*Q)])
  have hTw : (2:ℝ)^(p+1) ≤ Real.exp (4*Q) := by
    refine (pow_le_exp_mul' (by norm_num : (0:ℝ)<2) (p+1)).trans ?_
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hp1]
  have hSep : (2*(p:ℝ))^(p*p) ≤ Real.exp (16*Q^3) := by
    refine (pow_le_exp_mul' (show 0 < 2*(p:ℝ) by positivity) (p*p)).trans ?_
    apply Real.exp_le_exp.mpr
    push_cast
    have PP := pow_le_pow_left₀ hp₀.le hpQ 2
    have H := mul_le_mul PP hpQ hp₀.le (by positivity : 0 ≤ (2*Q)^2)
    nlinarith only [H]
  have hFact : ((n+p).factorial:ℝ) ≤ Real.exp (16*Q^2) := by
    have H : (((n+p:ℕ):ℝ)) ≤ 4*Q := by push_cast; linarith only [hnQ,hpQ]
    have HP : (0:ℝ) < ((n+p:ℕ):ℝ) := by positivity
    calc
      _ ≤ (((n+p:ℕ):ℝ))^(n+p) := by exact_mod_cast Nat.factorial_le_pow (n+p)
      _ ≤ Real.exp (((n+p:ℕ):ℝ)*((n+p:ℕ):ℝ)) := pow_le_exp_mul' HP _
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [pow_le_pow_left₀ HP.le H 2])
  have hX : X ≤ X₀ := by
    unfold X X₀
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) Real.pi_pos.le
  have hXd : Real.exp (6+(p:ℝ)*X*Real.exp 8) ≤ Real.exp ((6+2*X₀*Real.exp 8)*Q) := by
    have hX₀ : 0 < X₀ := by unfold X₀; positivity
    have HT := mul_le_mul hpQ hX (by unfold X; positivity) (by positivity : 0 ≤ 2*Q)
    have H := mul_le_mul_of_nonneg_right HT (Real.exp_pos 8).le
    apply Real.exp_le_exp.mpr
    nlinarith only [H,hQ1]
  have h2 : (2:ℝ) ≤ Real.exp (2*Q) := by
    have H := Real.add_one_le_exp (2*Q)
    linarith only [H,hQ1]
  have E : todaRelativeDerivativeEnvelope p n (Real.log Q) t =
      (((1+P)^2*(p:ℝ)*(2:ℝ)^(p+1))*U^(p-1)*J) *
        ((2*(2*(p:ℝ))^(p*p))*((n+p).factorial:ℝ)*Real.exp (6+(p:ℝ)*X*Real.exp 8)) := by
    change ((1+P)^2*((p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1))) /
      (Real.exp (-6-(p:ℝ)*X*Real.exp 8)*(1/(2*(p:ℝ)))^(p*p)/
        (2*((n+p).factorial:ℝ))) = _
    rw [show -6-(p:ℝ)*X*Real.exp 8=-(6+(p:ℝ)*X*Real.exp 8) by ring,Real.exp_neg,
      one_div,inv_pow]
    field_simp
    <;> ring
  rw [E]
  have H1 := mul_le_mul (mul_le_mul (mul_le_mul hA hBv hp₀.le (by positivity)) hTw
    (by positivity) (by positivity)) hUq' (by positivity) (by positivity)
  have H2 := mul_le_mul H1 hJq hJ.le (by positivity)
  have H3 := mul_le_mul (mul_le_mul (mul_le_mul h2 hSep (by positivity) (by positivity)) hFact
    (by positivity) (by positivity)) hXd (by positivity) (by positivity)
  calc
    _ ≤ _ := mul_le_mul H2 H3 (by positivity) (by positivity)
    _ = Real.exp ((14*Q^2+2*Q+4*Q)+43*Q^3-2*Q^4+
          (2*Q+16*Q^3+16*Q^2+(6+2*X₀*Real.exp 8)*Q)) := by
      simp only [← Real.exp_add,sub_eq_add_neg,neg_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have H : C*Q^3 ≤ Q^4 := by
        have H := mul_le_mul_of_nonneg_right hC (pow_nonneg hQ₀.le 3)
        nlinarith only [H]
      have hX₀ : 0 ≤ X₀ := by unfold X₀; positivity
      have HH := mul_le_mul_of_nonneg_left (hQ2.trans hQ3)
        (show 0 ≤ 2*X₀*Real.exp 8 by positivity)
      unfold C at H
      nlinarith only [H,HH,hQ2,hQ3,pow_nonneg hQ₀.le 3]

/-- The actual exterior mass and its first two derivatives are all
uniformly negligible compared with the positive central mass.
The first-mode signed Hankel is positive at every modeled rank,
including the q+1 boundary, on each fixed 0<t≤T. -/
theorem eventually_firstMode_joint_relative_tail (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℕ, p ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
      let n := 2*q-(p+1)-1
      let B := Real.log q
      let Z := todaCentralMass (p+1) n B
      let e := fun x => ∫ z, todaTailDensity (p+1) n z x ∂todaTailMeasure (p+1) B
      let ε := Real.exp (-(q:ℝ)^4)
      0 < Z t ∧ 0 < signedTodaJet (p+1) (psiFirstMode (2*q)) t ∧
        |e t| ≤ ε*Z t ∧ |deriv e t| ≤ ε*Z t ∧
          |deriv (deriv e) t| ≤ ε*Z t := by
  have hCast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hCast
  filter_upwards [eventually_todaRelativeDerivativeEnvelope_superexp T,
    eventually_ge_atTop (16:ℕ),hLog.eventually (eventually_ge_atTop (T+2)),
    (tendsto_order.1 hSmall).2 (Real.exp (-2)/8) (by positivity)]
    with q hTail hq hLog' hS p hp t ht
  intro n B Z e ε
  have hqR : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith only [hqR]
  have hp' : 0 < p+1 := by omega
  have hn : 2 < n := by dsimp [n]; omega
  have hB : 2 ≤ B-t := by
    change T+2 ≤ B at hLog'
    linarith only [hLog',ht.2]
  have hB₀ : 0 ≤ B := by linarith only [hB,ht.1]
  have hcut : B-t ≤ ((n+(p+1)+1:ℕ):ℝ)/4 * Real.exp (-2) := by
    have H := (div_lt_iff₀ hq₀).mp hS
    change B < Real.exp (-2)/8*(q:ℝ) at H
    have J : (q:ℝ) ≤ ((n+(p+1)+1:ℕ):ℝ) := by
      exact_mod_cast (show q ≤ n+(p+1)+1 by dsimp [n]; omega)
    nlinarith only [H,ht.1,mul_le_mul_of_nonneg_right J (Real.exp_pos (-2)).le,
      mul_nonneg hq₀.le (Real.exp_pos (-2)).le]
  have hstart : 4*((n:ℝ)+6+10*(p+1:ℕ))*B ≤ Real.pi*Real.exp (4*B) := by
    have H : ((n:ℝ)+6+10*(p+1:ℕ)) ≤ 13*(q:ℝ) := by
      have Hn : (n:ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast (show n ≤ 2*q by dsimp [n]; omega)
      have Hp : ((p:ℝ)+1) ≤ (q:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ hp)
      push_cast
      linarith only [Hn,Hp,hqR]
    have Hlog : B ≤ (q:ℝ) := (Real.log_le_sub_one_of_pos hq₀).trans (by linarith)
    have E : Real.exp (4*B) = (q:ℝ)^4 := by
      unfold B
      rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hq₀]
    have hq₃ : (256:ℝ) ≤ (q:ℝ)^2 := by
      simpa only [show (256:ℝ)=(16:ℝ)^2 by norm_num] using
        pow_le_pow_left₀ (by norm_num : 0 ≤ (16:ℝ)) hqR 2
    rw [E]
    calc
      _ ≤ 4*(13*(q:ℝ))*(q:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left H (by norm_num)) Hlog hB₀ (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right hq₃ (sq_nonneg (q:ℝ)),
          mul_le_mul_of_nonneg_right Real.pi_gt_three.le (pow_nonneg hq₀.le 4),
          sq_nonneg (q:ℝ)]
  have H := todaTail_relative_to_central hp' hn ht.1 hB hcut hstart
  have hZ : 0 < Z t := H.1
  have hT : todaRelativeDerivativeEnvelope (p+1) n B t ≤ ε :=
    hTail (p+1) n hp' (by omega) (by dsimp [n]; omega) t ht.2
  have h0 : |e t| ≤ ε*Z t := (div_le_iff₀ hZ).mp (H.2.1.trans hT)
  have h1 : |deriv e t| ≤ ε*Z t := (div_le_iff₀ hZ).mp (H.2.2.1.trans hT)
  have h2 : |deriv (deriv e) t| ≤ ε*Z t := (div_le_iff₀ hZ).mp (H.2.2.2.trans hT)
  have hε : ε<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hq₀ 4))
  have hFull : 0 < todaFullMass (p+1) n t := by
    have H : todaFullMass (p+1) n t=Z t+e t := todaFullMass_eq_central_add_tail hn ht.1.le
    rw [H]
    have K := mul_lt_mul_of_pos_right hε hZ
    linarith only [K,(abs_le.mp h0).1]
  have hpm : 2*((p+1)-1) ≤ 2*q := by omega
  exact ⟨hZ,(firstMode_log_curvature_eq_fullMass hp' hpm hn ht.1 hFull).1,h0,h1,h2⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_todaRelativeDerivativeEnvelope_superexp

#print axioms Nuttall.LimitTwo.eventually_firstMode_joint_relative_tail
