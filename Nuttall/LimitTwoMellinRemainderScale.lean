import Nuttall.LimitTwoMellinWholeModeBound
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Put the earlier far/high/integrated error estimates on the
same scale as the actual principal saddle. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology

private theorem criticalAmplitude_basePhase_re :
    (mellinBasePhase mellinBaseUpperSaddle 0).re=Real.log mellinSaddleHeight-1 := by
  unfold mellinBaseUpperSaddle
  rw [mellinBasePhase_real_on_positive_axis mellinSaddleHeight_pos]
  have E : Real.pi*mellinSaddleHeight/8=1 := by
    unfold mellinSaddleHeight
    field_simp [Real.pi_ne_zero]
  rw [E]

private theorem eventually_criticalDerivativeAmplitude_le_base_exp :
    ∃ C > (0:ℝ), ∀ᶠ a : ℕ in atTop,
      criticalDerivativeAmplitude a ≤ C*Real.sqrt (a:ℝ)*
        Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+
          (a:ℝ)*(mellinBasePhase mellinBaseUpperSaddle 0).re) := by
  let C := (Real.sqrt Real.pi+1)*Real.sqrt 2
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have H := Stirling.tendsto_stirlingSeq_sqrt_pi.eventually
    (Iic_mem_nhds (lt_add_one (Real.sqrt Real.pi)))
  filter_upwards [H,eventually_gt_atTop 0] with a HA ha
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have HSt : (a.factorial:ℝ)≤(Real.sqrt Real.pi+1)*
      (Real.sqrt (2*(a:ℝ))*((a:ℝ)/Real.exp 1)^a) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact HA
  unfold criticalDerivativeAmplitude
  have hS := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left HSt (by positivity : 0≤(a:ℝ)*Real.sqrt (a:ℝ)))
    (by positivity : 0≤(Real.pi/8)⁻¹^a)
  refine hS.trans_eq ?_
  rw [criticalAmplitude_basePhase_re]
  have E : (Real.pi/8)⁻¹=mellinSaddleHeight := by unfold mellinSaddleHeight; ring
  rw [E,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  have Ea : ((a:ℝ)/Real.exp 1)^a=Real.exp ((a:ℝ)*(Real.log (a:ℝ)-1)) := by
    rw [Real.exp_nat_mul,Real.exp_sub,Real.exp_log haR]
  have Eh : mellinSaddleHeight^a=Real.exp ((a:ℝ)*Real.log mellinSaddleHeight) := by
    rw [Real.exp_nat_mul,Real.exp_log mellinSaddleHeight_pos]
  rw [Ea,Eh]
  have EE : (((a:ℝ)+3/2)*Real.log (a:ℝ)+
      (a:ℝ)*(Real.log mellinSaddleHeight-1)) =
      Real.log (a:ℝ)+Real.log (a:ℝ)/2+
      (a:ℝ)*(Real.log (a:ℝ)-1)+(a:ℝ)*Real.log mellinSaddleHeight := by ring
  rw [EE]
  simp_rw [Real.exp_add]
  have EL : Real.exp (Real.log (a:ℝ)/2)=Real.sqrt (a:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos haR]
    congr 1
    ring
  rw [Real.exp_log haR,EL]
  unfold C
  ring

/-- Relative to the true principal mode envelope, any earlier error
on scale A_a times exp(-γ a) is exponentially small, after shrinking
only the principal x-neighborhood. The fixed distant-mode mask
may have been chosen earlier with any positive cutoff. -/
theorem eventually_criticalDerivativeAmplitude_exp_small_on_actual_peak_of_RR (T γ : ℝ)
    (hγ : 0<γ) :
    ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, |x|≤d →
          ∀ w∈closedBall mellinBaseUpperSaddle d,
            let a := criticalWindowRadius q
            criticalDerivativeAmplitude a*Real.exp (-γ*(a:ℝ)) ≤
              C*Real.exp (-(γ/2)*(a:ℝ))*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t x w‖ := by
  obtain ⟨C,hC,HA⟩ := eventually_criticalDerivativeAmplitude_le_base_exp
  obtain ⟨d,hd,HD⟩ := eventually_mellinPerturbedPhase_re_near_base_lower_of_RR T (γ/4) (by positivity)
  refine ⟨d,C,hd,hC,?_⟩
  filter_upwards [tendsto_criticalWindowRadius_atTop.eventually HA,HD,eventually_criticalFloor_bounds,
    eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR T mellinSaddleHeight (γ/4)
      mellinSaddleHeight_pos (by positivity)]
    with q HAq HDq HF HS r hr hRR t ht x hx w hw a
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  have ha : 0≤(a:ℝ) := by positivity
  have Hphase := HDq r hr hRR t ht x hx w hw
  have Hψ := HS r hr hRR t ht
  have HK : Real.exp (P+(a:ℝ)*(S₀-γ/2))≤‖mellinSaddleFactor q t x w‖ := by
    rw [norm_mellinSaddleFactor]
    change _ ≤ Real.exp (P+t+(a:ℝ)*(mellinPerturbedPhase q t x w).re)*
      ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)‖
    rw [show P+(a:ℝ)*(S₀-γ/2)=(P+(a:ℝ)*(S₀-γ/4))+(-(γ/4)*(a:ℝ)) by ring,Real.exp_add]
    apply mul_le_mul
    · apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left Hphase ha,ht.1.le]
    · exact Hψ
    · positivity
    · positivity
  calc
    _ ≤ C*Real.sqrt (a:ℝ)*Real.exp (P+(a:ℝ)*S₀)*Real.exp (-γ*(a:ℝ)) :=
      mul_le_mul_of_nonneg_right HAq (Real.exp_pos _).le
    _ = C*Real.exp (-(γ/2)*(a:ℝ))*Real.sqrt (a:ℝ)*Real.exp (P+(a:ℝ)*(S₀-γ/2)) := by
      rw [show P+(a:ℝ)*S₀=(γ/2)*(a:ℝ)+(P+(a:ℝ)*(S₀-γ/2)) by ring]
      rw [Real.exp_add]
      have H : Real.exp ((γ/2)*(a:ℝ))*Real.exp (-γ*(a:ℝ))=Real.exp (-(γ/2)*(a:ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (C*Real.sqrt (a:ℝ))*Real.exp (P+(a:ℝ)*(S₀-γ/2))*
            (Real.exp ((γ/2)*(a:ℝ))*Real.exp (-γ*(a:ℝ))) := by ring
        _ = _ := by rw [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left HK (by positivity)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_criticalDerivativeAmplitude_exp_small_on_actual_peak_of_RR
