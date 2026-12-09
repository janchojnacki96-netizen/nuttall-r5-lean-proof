import Nuttall.LimitTwoGammaSectorStirling
import Mathlib.Analysis.Complex.Liouville

/-! Uniform derivatives of the *relative* Stirling error on a
strictly smaller sector, using Cauchy rather than a new expansion. -/
namespace Nuttall.LimitTwo

open Complex Metric Set

noncomputable def gammaSectorStirlingRelativeError (w : ℂ) : ℂ :=
  Complex.Gamma w/((Real.sqrt (2*Real.pi):ℂ)*Complex.exp ((w-1/2)*Complex.log w-w))-1

theorem gammaSectorStirlingRelativeError_norm_le {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) (hW : w≠0)
    (hLarge : 1/(8*η) ≤ ‖w‖) :
    ‖gammaSectorStirlingRelativeError w‖ ≤ (1/(4*η))/‖w‖ := by
  obtain ⟨Hexp,Hnorm⟩ := Gamma_eq_sectorStirling hη hη₁ hw hW
  have hC : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  have hE : (Real.sqrt (2*Real.pi):ℂ)*Complex.exp ((w-1/2)*Complex.log w-w) ≠ 0 :=
    mul_ne_zero hC (Complex.exp_ne_zero _)
  unfold gammaSectorStirlingRelativeError
  rw [Hexp,Complex.exp_add,← mul_assoc,mul_div_cancel_left₀ _ hE]
  have hSmall : ‖gammaSectorStirlingRemainder w‖ ≤ 1 := by
    apply Hnorm.trans
    rw [← div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.mpr hW)).mpr hLarge
  exact (Complex.norm_exp_sub_one_le hSmall).trans ((mul_le_mul_of_nonneg_left Hnorm (by norm_num)).trans_eq
    (by ring))

/-- Controlled relative-error derivatives for any fixed order. Both
the radius and the uniform constants are explicit sector data. -/
theorem gammaSectorStirlingRelativeError_deriv_le {w : ℂ} {η : ℝ}
    (hη : 0<η) (hη₁ : η≤1) (hw : (2*η-1)*‖w‖ ≤ w.re) (hW : w≠0)
    (hLarge : 1/η ≤ ‖w‖) (k : ℕ) :
    ‖iteratedDeriv k gammaSectorStirlingRelativeError w‖ ≤
      ((k.factorial:ℝ)*(1/η)/((η/4)^k))/(‖w‖^(k+1)) := by
  let r := ‖w‖
  let R := (η/4)*r
  have hr : 0 < r := norm_pos_iff.mpr hW
  have hR : 0 < R := mul_pos (by positivity) hr
  have hB (z : ℂ) (hz : z∈closedBall w R) :
      (η-1)*‖z‖ ≤ z.re ∧ r/2 ≤ ‖z‖ := by
    have hδ : ‖z-w‖ ≤ R := by rw [← dist_eq_norm]; exact hz
    have hδ' : ‖w-z‖ ≤ R := by rw [norm_sub_rev]; exact hδ
    have hrz : r ≤ ‖z‖+R := calc
      r = ‖z+(w-z)‖ := by
        unfold r
        rw [show z+(w-z)=w by ring]
      _ ≤ ‖z‖+‖w-z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hδ' _
    have hR₂ : R ≤ r/2 := by
      unfold R
      exact (mul_le_mul_of_nonneg_right (by linarith only [hη₁] : η/4≤1/2) hr.le).trans_eq (by ring)
    refine ⟨?_,by linarith only [hrz,hR₂]⟩
    have hRe : w.re - z.re ≤ R := by
      rw [← Complex.sub_re]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hδ')
    have hzR : (η-1)*‖z‖ ≤ (η-1)*(r-R) := by
      exact mul_le_mul_of_nonpos_left (by linarith only [hrz]) (sub_nonpos.mpr hη₁)
    have hzR' : (η-1)*‖z‖ ≤ (η-1)*r+R := by
      apply hzR.trans
      nlinarith only [mul_nonneg hη.le hR.le]
    change (2*η-1)*r ≤ w.re at hw
    unfold R at *
    linarith only [hw,hRe,hzR',mul_nonneg hη.le hr.le]
  have HD : DifferentiableOn ℂ gammaSectorStirlingRelativeError (closedBall w R) := by
    intro z hz
    obtain ⟨hSector,hNorm⟩ := hB z hz
    have hz₀ : z≠0 := norm_pos_iff.mp ((half_pos hr).trans_le hNorm)
    have hSlit : z∈slitPlane := by
      have H := translated_slit_of_sector (u:=0) (half_pos hη)
        (by linarith only [hη₁]) (by linarith only [hSector]) hz₀ (by norm_num)
      simpa using H
    have hGamma : DifferentiableAt ℂ Gamma z := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      rw [hn,mem_slitPlane_iff] at hSlit
      simp at hSlit
      exact (not_lt_of_ge (by positivity : (0:ℝ) ≤ n)) hSlit
    have hD : DifferentiableAt ℂ (fun z : ℂ => (Real.sqrt (2*Real.pi):ℂ)*
        Complex.exp ((z-1/2)*Complex.log z-z)) z := by
      exact ((((differentiableAt_id.sub_const _).mul
        (Complex.hasDerivAt_log hSlit).differentiableAt).sub differentiableAt_id).cexp).const_mul _
    have hC : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
    exact ((hGamma.div hD (mul_ne_zero hC (Complex.exp_ne_zero _))).sub_const 1).differentiableWithinAt
  have HB (z : ℂ) (hz : z∈sphere w R) :
      ‖gammaSectorStirlingRelativeError z‖ ≤ (1/η)/r := by
    obtain ⟨hSector,hNorm⟩ := hB z (sphere_subset_closedBall hz)
    have hz₀ : 0<‖z‖ := (half_pos hr).trans_le hNorm
    have hL : 1/(8*(η/2)) ≤ ‖z‖ := by
      calc
        _ = (1/η)/4 := by ring
        _ ≤ r/2 := by linarith only [hLarge,inv_nonneg.mpr hη.le,show 0≤1/η by positivity]
        _ ≤ _ := hNorm
    refine (gammaSectorStirlingRelativeError_norm_le (half_pos hη)
      (by linarith only [hη₁]) (by linarith only [hSector]) (norm_pos_iff.mp hz₀) hL).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) (half_pos hr) hNorm).trans_eq (by ring)
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (HD.diffContOnCl_ball subset_rfl) HB).trans_eq ?_
  unfold R r
  rw [mul_pow,pow_succ]
  ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.gammaSectorStirlingRelativeError_deriv_le
