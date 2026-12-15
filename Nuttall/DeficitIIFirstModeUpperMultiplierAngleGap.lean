import Nuttall.DeficitIISignedEndpointMultiplier
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set MeasureTheory PhaseGraphSlope EndpointMultiplier EndpointPositivity
open scoped Interval
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Uniform real-part upper bound in the signed endpoint box, using
the exact same multiplier in the collar (not a frozen limit). -/
theorem firstMode_upper_multiplier_re_le_linear
    {a b u h R e : ℝ} (hu : 1/2 ≤ u) (hh : 0 ≤ h) (hR : 1 ≤ R)
    (he : 0 ≤ e) (hb : 1 ≤ b) (ha : |a| ≤ 1/16) :
    (phaseM u h R e (endpointPoint a b 1)).re ≤ 2*|a|+4*e := by
  let A := endpointPoint a b 1
  let D := phaseDenom u h A
  have hDim (s : ℝ) : (D s).im = s*b := by
    simp [D,A,endpointPoint,phaseDenom,Complex.mul_im]
  have hDre (s : ℝ) : (D s).re = (1-s)*(u+h*s)+s*a := by
    simp [D,A,endpointPoint,phaseDenom,Complex.mul_re]
  have hGap (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : 1/4 ≤ ‖D s‖ := by
    by_cases h₀ : s ≤ 1/4
    · have hProd : (1-s)*(1/2) ≤ (1-s)*(u+h*s) :=
        mul_le_mul_of_nonneg_left (hu.trans (le_add_of_nonneg_right (mul_nonneg hh hs.1)))
          (sub_nonneg.mpr hs.2)
      have hNeg : -(1/16:ℝ) ≤ a := (abs_le.mp ha).1
      have hSA := mul_le_mul_of_nonneg_left hNeg hs.1
      have hPos : 1/4 ≤ (D s).re := by
        rw [hDre]
        nlinarith only [hProd,hSA,h₀]
      exact hPos.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · have hProd : s*1 ≤ s*b := mul_le_mul_of_nonneg_left hb hs.1
      have hPos : 1/4 ≤ (D s).im := by
        rw [hDim]
        linarith only [hProd,lt_of_not_ge h₀]
      exact hPos.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hDn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : D s ≠ 0 := by
    intro h
    have hg := hGap s hs
    rw [h,norm_zero] at hg
    norm_num at hg
  have hDc : ContinuousOn D (Icc 0 1) := by
    unfold D phaseDenom
    fun_prop
  have hIc : ContinuousOn (fun s => (D s)⁻¹) (Icc 0 1) := hDc.inv₀ hDn
  have hI : IntervalIntegrable (fun s => (D s)⁻¹) volume (0:ℝ) 1 :=
    hIc.intervalIntegrable_of_Icc (by norm_num)
  let J := ∫ s in (0:ℝ)..1, (D s)⁻¹
  have hj : J.re ≤ 4 := by
    have hre : J.re = ∫ s in (0:ℝ)..1, ((D s)⁻¹).re := by
      simpa only [J,Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hI).symm
    rw [hre]
    calc
      _ ≤ ∫ _s in (0:ℝ)..1, (4:ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
          (Complex.continuous_re.comp_continuousOn hIc |>.intervalIntegrable_of_Icc (by norm_num))
          intervalIntegrable_const
        intro s hs
        have hInv : ‖(D s)⁻¹‖ ≤ 4 := by
          rw [norm_inv,← one_div]
          apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/4).trans_le (hGap s hs))).2
          linarith only [hGap s hs]
        exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hInv
      _ = 4 := by simp
  have hb2 : 1 ≤ b^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hb 2
  have hDen : 1 ≤ a^2+b^2 := by linarith only [hb2,sq_nonneg a]
  have hRat : A⁻¹.re ≤ |a| := by
    have hNs : Complex.normSq A = a^2+b^2 := by
      rw [Complex.normSq_apply]
      change a*a+((1:ℝ)*b)*(1*b) = a^2+b^2
      ring
    rw [Complex.inv_re,hNs]
    change a/(a^2+b^2) ≤ |a|
    apply (div_le_iff₀ ((zero_lt_one : (0:ℝ)<1).trans_le hDen)).2
    exact (le_abs_self a).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hDen (abs_nonneg a))
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hR₂ : 2/R ≤ 2 := (div_le_iff₀ hR₀).2 (by linarith only [hR])
  change (phaseM u h R e A).re ≤ _
  change (((2/R:ℝ):ℂ)*A⁻¹+(e:ℂ)*J).re ≤ _
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hP := (mul_le_mul_of_nonneg_left hRat (div_nonneg (by norm_num) hR₀.le)).trans
    (mul_le_mul_of_nonneg_right hR₂ (abs_nonneg a))
  linarith only [hP,mul_le_mul_of_nonneg_left hj he]

/-- At the literal signed saddle the balance line cannot occur once
epsilon is small. This is the scalar input to the upper zero seed. -/
theorem firstMode_upper_multiplier_angle_gap
    {e lam : ℝ} (S : TempoA16Saddle e lam) (he : 0 ≤ e)
    (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e) :
    let M := phaseM S.u S.h S.R e (endpointPoint S.a S.b 1)
    M.re < -M.im := by
  intro M
  have he1 : e ≤ 1 := by linarith only [heSmall]
  obtain ⟨ha,hu,hh,hb,_,_⟩ := a19_saddle_box S he1 hbudget
  have hMR : M.re ≤ 2*|S.a|+4*e :=
    firstMode_upper_multiplier_re_le_linear S.u_lower S.h_pos.le (by linarith only [S.R_box.1]) he hb ha
  have hMI : (2/27:ℝ) ≤ -M.im := by
    have hI := (a19_signed_endpoint_input S he he1 hbudget (Or.inl (rfl : (1:ℝ)=1))).2.2.2.1
    simpa only [M,add_zero,neg_one_mul] using hI
  have hs : 2*|S.a|+4*e < (2/27:ℝ) := by linarith only [heSmall,hbudget]
  exact hMR.trans_lt (hs.trans_le hMI)

end
end Nuttall.DeficitII
