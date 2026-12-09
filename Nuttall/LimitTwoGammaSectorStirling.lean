import Nuttall.LimitTwoGammaSectorSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Sector Stirling with a controlled exponential remainder.
Start from the exact Gauss sequence and never take a global logarithm
of the Gamma function. -/
namespace Nuttall.LimitTwo

open Complex Set Filter
open scoped Topology

noncomputable def gammaStirlingRealLog (n : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq n)+Real.log 2/2

private theorem gammaStirlingRealLog_eq {n : ℕ} (hn : 0<n) :
    gammaStirlingRealLog n = Real.log (n.factorial:ℝ)-((n:ℝ)+1/2)*Real.log n+n := by
  have H : (0:ℝ)<n := by exact_mod_cast hn
  unfold gammaStirlingRealLog
  rw [Stirling.log_stirlingSeq_formula,Real.log_mul (by norm_num) H.ne',
    Real.log_div H.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

private theorem tendsto_gammaStirlingRealLog :
    Tendsto gammaStirlingRealLog atTop (𝓝 (Real.log (Real.sqrt (2*Real.pi)))) := by
  have Hpi : 0 < Real.pi := Real.pi_pos
  have hS : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Hpi
  have H := ((Real.continuousAt_log hS.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).add_const
    (Real.log 2/2)
  have E : Real.log (Real.sqrt (2*Real.pi)) = Real.log (Real.sqrt Real.pi)+Real.log 2/2 := by
    rw [Real.log_sqrt (by positivity : 0 ≤ 2*Real.pi),Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by norm_num) Real.pi_ne_zero]
    ring
  rw [E]
  exact H

noncomputable def gammaGaussSectorLog (w : ℂ) (n : ℕ) : ℂ :=
  (gammaStirlingRealLog n:ℂ)+(w-1/2)*Complex.log w-
    (2:ℂ)⁻¹*(∑ k ∈ Finset.range n, gammaLogSectorLocalError w k) -
    (w+(n:ℂ)+1/2)*Complex.log (1+w/(n:ℂ))

/-- Exact exponential form of the finite Gauss approximation.
The terms on the right have limits without choosing a log of Gamma. -/
theorem exp_gammaGaussSectorLog_eq {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) (hW : w≠0)
    {n : ℕ} (hn : 0<n) :
    Complex.exp (gammaGaussSectorLog w n) = Complex.GammaSeq w n := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hZ (k : ℕ) : w+(k:ℂ) ≠ 0 := by
    have H := gamma_sector_translate_norm_lower (w:=w) (u:=(k:ℝ)) (by positivity) hη.le hη₁ hw
    have hp : 0 < Real.sqrt η*(‖w‖+(k:ℝ)) :=
      mul_pos (Real.sqrt_pos.mpr hη) (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hW) (by positivity))
    exact norm_pos_iff.mp (by simpa using hp.trans_le H)
  have hFactor : w+(n:ℂ)=(n:ℂ)*(1+w/(n:ℂ)) := by field_simp; ring
  have hLarg : 1+w/(n:ℂ) ≠ 0 := by
    intro E
    exact hZ n (by rw [hFactor,E,mul_zero])
  have hLog : Complex.log (w+(n:ℂ)) = (Real.log (n:ℝ):ℂ)+Complex.log (1+w/(n:ℂ)) := by
    rw [hFactor]
    exact Complex.log_ofReal_mul hnR hLarg
  have HE : gammaGaussSectorLog w n =
      (w:ℂ)*(Real.log (n:ℝ):ℂ)+(Real.log (n.factorial:ℝ):ℂ)-
        (∑ k ∈ Finset.range (n+1), Complex.log (w+(k:ℂ))) := by
    unfold gammaGaussSectorLog
    rw [gammaStirlingRealLog_eq hn,gammaLogSectorSum_exact hη hη₁ hw hW,
      gammaLogSectorPrimitive,gammaLogSectorPrimitive,hLog]
    push_cast
    ring
  rw [HE,Complex.exp_sub,Complex.exp_add,Complex.exp_sum,Complex.GammaSeq]
  have hF : Complex.exp (Real.log (n.factorial:ℝ):ℂ) = (n.factorial:ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log (by positivity),Complex.ofReal_natCast]
  have hN : Complex.exp (w*(Real.log (n:ℝ):ℂ)) = (n:ℂ)^w := by
    rw [Complex.cpow_def_of_ne_zero hnC,mul_comm w,← Complex.ofReal_natCast,Complex.ofReal_log hnR.le]
  rw [hF,hN]
  congr 1
  exact Finset.prod_congr rfl (fun k _ => Complex.exp_log (hZ k))

private theorem tendsto_gammaSectorLogNearOne (w : ℂ) :
    Tendsto (fun n : ℕ => (w+(n:ℂ)+1/2)*Complex.log (1+w/(n:ℂ))) atTop (𝓝 w) := by
  have H₁ : Tendsto (fun n : ℕ => (n:ℂ)*(w/(n:ℂ))) atTop (𝓝 w) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    field_simp
  have Hmain := Complex.tendsto_nat_mul_log_one_add_of_tendsto H₁
  have HinvR : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have Hinv : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp HinvR
  have Hzero : Tendsto (fun n : ℕ => w/(n:ℂ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using Hinv.const_mul w
  have Hunit : Tendsto (fun n : ℕ => 1+w/(n:ℂ)) atTop (𝓝 1) := by
    simpa using Hzero.const_add 1
  have Hlog : Tendsto (fun n : ℕ => Complex.log (1+w/(n:ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.log_one] using
      (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto.comp Hunit
  have HA := Hmain.add (Hlog.const_mul (w+1/2))
  convert HA using 1
  · funext n; ring
  · simp

noncomputable def gammaSectorStirlingRemainder (w : ℂ) : ℂ :=
  -(2:ℂ)⁻¹*(∑' k : ℕ, gammaLogSectorLocalError w k)

/-- Sector Stirling with an actual, absolutely convergent exponential
remainder, uniformly bounded by an inverse radius. The proof uses the
Gamma sequence and real Stirling, not a complex-sector axiom. -/
theorem Gamma_eq_sectorStirling {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) (hW : w≠0) :
    Complex.Gamma w = (Real.sqrt (2*Real.pi):ℂ)*
      Complex.exp ((w-1/2)*Complex.log w-w+gammaSectorStirlingRemainder w) ∧
    ‖gammaSectorStirlingRemainder w‖ ≤ (1/(8*η))*‖w‖⁻¹ := by
  obtain ⟨Hsum,Hnorm⟩ := gammaLogSectorLocalError_summable hη hη₁ hw hW
  let C := Real.sqrt (2*Real.pi)
  have hC : 0<C := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have H1 : Tendsto (fun n => (gammaStirlingRealLog n:ℂ)) atTop (𝓝 ((Real.log C:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_gammaStirlingRealLog
  have H2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gammaLogSectorLocalError w k) atTop
      (𝓝 (∑' k : ℕ, gammaLogSectorLocalError w k)) := Hsum.hasSum.tendsto_sum_nat
  have H3 := ((H1.add_const ((w-1/2)*Complex.log w)).sub (H2.const_mul (2:ℂ)⁻¹)).sub
      (tendsto_gammaSectorLogNearOne w)
  have H4 := (Complex.continuous_exp.tendsto _).comp H3
  have HE : Complex.GammaSeq w =ᶠ[atTop] fun n => Complex.exp (gammaGaussSectorLog w n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (exp_gammaGaussSectorLog_eq hη hη₁ hw hW hn).symm
  have H := tendsto_nhds_unique (Complex.GammaSeq_tendsto_Gamma w) (H4.congr' HE.symm)
  refine ⟨?_,?_⟩
  · rw [H]
    rw [show ((Real.log C:ℝ):ℂ)+(w-1/2)*Complex.log w-
        (2:ℂ)⁻¹*(∑' k : ℕ, gammaLogSectorLocalError w k)-w =
        ((Real.log C:ℝ):ℂ)+((w-1/2)*Complex.log w-w+gammaSectorStirlingRemainder w) by
          unfold gammaSectorStirlingRemainder; ring,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hC]
  · unfold gammaSectorStirlingRemainder
    rw [norm_mul,norm_neg,norm_inv]
    norm_num
    exact (mul_le_mul_of_nonneg_left Hnorm (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exp_gammaGaussSectorLog_eq
#print axioms Nuttall.LimitTwo.Gamma_eq_sectorStirling
