import Nuttall.LimitTwoThetaActualFarModes
import Nuttall.LimitTwoAllModeCauchy
import Nuttall.LimitTwoDifferentialTailBudget
import Nuttall.LimitTwoDifferentialTailScales

/-! Actual (10.2) for the differential indices l>B, with a sum of
absolute values over all theta modes, including the near modes. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology BigOperators

/-- The discarded differential terms l=B+v, 1≤v≤a−B.
The coefficient definition extends the symbol by zero for l>q. -/
noncomputable def thetaDifferentialTailAbs (q a B : ℕ) (t : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc 1 (a-B),
    |thetaDifferentialCoefficient q t (B+v)| *
      (∑' j, |iteratedDeriv (a-(B+v)) (W5.phiSummand j) t|)

/-- Actual (10.2) under the same RR hypothesis as (7.4). The proof
uses a fixed inner circle, includes h=0 and bounds the sum of
absolute values of all the separate modes, not only the signed sum. -/
theorem thetaDifferentialTailAbs_exp_decay_eventually_of_RR {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
      ∀ t ∈ Icc t₀ T,
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      (∀ v ∈ Finset.Icc 1 (a-B), Summable (fun j =>
        |iteratedDeriv (a-(B+v)) (W5.phiSummand j) t|)) ∧
      thetaDifferentialTailAbs q a B t ≤ criticalDerivativeAmplitude a*Real.exp (-(q:ℝ)/16) := by
  let R : ℝ := Real.pi/8
  have hR : 0 < R := by unfold R; positivity
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C,hC,hCauchy⟩ := exists_all_theta_derivative_abs_tsum_le (ρ := Real.pi/4) ht
    (by positivity) (by linarith [Real.pi_pos])
  let k := R/2*(8*modeCofactorShapeConst)
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [thetaBorderVector_7_4_eventually_compact_of_RR T,
    eventually_criticalFloor_bounds,eventually_differential_floor_bounds,
    eventually_differential_envelope_exp_decay hC hk] with q h7 hF hG hSc
  intro r hr hRR t ht' a B
  let E := thetaBorderAmplitude q
  let K := 2*thetaColumnScale q
  let V := R*K/2
  let S := Finset.Icc 1 (a-B)
  let A₀ := (a.factorial:ℝ)*R⁻¹^a
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  have hE : 1 ≤ E := h7.1
  have hx : 0 < Real.log q := zero_lt_one.trans_le hF.1
  have hK : 0 ≤ K := by unfold K thetaColumnScale; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hS (v : ℕ) (hv : v ∈ S) : B+v ≤ a := by
    have H := Finset.mem_Icc.mp hv
    have hBA := hG.2.1
    change 2*B ≤ a at hBA
    omega
  have hS' (v : ℕ) (hv : v ∈ S) :
      (∑' j, |iteratedDeriv (a-(B+v)) (W5.phiSummand j) t|) ≤
        C*((a-(B+v)).factorial:ℝ)*(2/R)^(a-(B+v)) := by
    have EE : 4/(Real.pi/4) = 2/R := by unfold R; field_simp [Real.pi_ne_zero]; ring
    simpa only [EE] using (hCauchy (a-(B+v)) ht'.1 ht'.2).2
  have htI : t ∈ Ioc (0:ℝ) T := ⟨ht₀.trans_le ht'.1,ht'.2⟩
  have hTau (v : ℕ) (hv : v ∈ S) :
      |thetaDifferentialCoefficient q t (B+v)| *
        (∑' j, |iteratedDeriv (a-(B+v)) (W5.phiSummand j) t|) ≤
          C*E*2^a*A₀*((V^(B+v)/((B+v).factorial:ℝ)) *
            (((a-(B+v)).factorial:ℝ)/(a.factorial:ℝ))) := by
    let l := B+v
    have hla : l ≤ a := hS v hv
    have hfac : (a.factorial:ℝ) ≠ 0 := by positivity
    have HH : (2/R)^a*(R/2)^l = (2/R)^(a-l) := by
      rw [show a=(a-l)+l by omega, Nat.add_sub_cancel, pow_add, mul_assoc, ← mul_pow]
      have H : (2/R)*(R/2)=1 := by field_simp
      rw [H,one_pow,mul_one]
    calc
      _ ≤ (E*K^l/(l.factorial:ℝ))*(C*((a-l).factorial:ℝ)*(2/R)^(a-l)) := by
        apply mul_le_mul (thetaDifferentialCoefficient_factorial_bound_of_border
          hE hK (h7.2.2 r hr hRR t htI) l) (hS' v hv) (tsum_nonneg (fun _ => abs_nonneg _)) (by positivity)
      _ = _ := by
        unfold V A₀
        change (E*K^l/(l.factorial:ℝ))*(C*((a-l).factorial:ℝ)*(2/R)^(a-l)) =
          C*E*2^a*((a.factorial:ℝ)*R⁻¹^a)*
            (((R*K/2)^l/(l.factorial:ℝ))*(((a-l).factorial:ℝ)/(a.factorial:ℝ)))
        rw [← HH, show R*K/2=(R/2)*K by ring, mul_pow, div_pow, inv_pow]
        field_simp
        <;> simp only [K]
        have H : (1/2:ℝ)^l*(2:ℝ)^l=1 := by rw [← mul_pow]; norm_num
        calc
          _ = thetaColumnScale q^l*R^l*((1/2:ℝ)^l*(2:ℝ)^l) := by ring
          _ = _ := by rw [H,mul_one,show R*(2*thetaColumnScale q)/2=thetaColumnScale q*R by ring,mul_pow]
  refine ⟨fun v _ => (hCauchy (a-(B+v)) ht'.1 ht'.2).1, ?_⟩
  have hBound : thetaDifferentialTailAbs q a B t ≤
      C*E*2^a*A₀*((2*V/(a:ℝ))^B/(B.factorial:ℝ)*Real.exp (2*Real.sqrt V)) := by
    unfold thetaDifferentialTailAbs
    refine (Finset.sum_le_sum hTau).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (differential_tail_factorial_budget (by have H := hF.2.2.1; omega) hG.2.1 hV S hS) (by positivity)
  have EV : V=k*(q:ℝ)^2/Real.log q := by unfold V K thetaColumnScale k; ring
  have hDecay : C*E*2^a*((2*V/(a:ℝ))^B/(B.factorial:ℝ))*Real.exp (2*Real.sqrt V) ≤
      Real.exp (-(q:ℝ)/16) := by
    rw [EV]
    refine le_trans ?_ hSc
    gcongr
    exact h7.2.1
  have hA : A₀ ≤ criticalDerivativeAmplitude a := by
    have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast hF.2.2.1
    have H : 1 ≤ ((a:ℝ)*Real.sqrt a) :=
      one_le_mul_of_one_le_of_one_le ha₁ (by simpa using Real.sqrt_le_sqrt ha₁)
    calc
      _ ≤ ((a:ℝ)*Real.sqrt a)*A₀ := le_mul_of_one_le_left hA₀ H
      _ = _ := by unfold A₀ R criticalDerivativeAmplitude; ring
  calc
    _ ≤ _ := hBound
    _ = A₀*(C*E*2^a*((2*V/(a:ℝ))^B/(B.factorial:ℝ))*Real.exp (2*Real.sqrt V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hDecay hA₀
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaDifferentialTailAbs_exp_decay_eventually_of_RR
