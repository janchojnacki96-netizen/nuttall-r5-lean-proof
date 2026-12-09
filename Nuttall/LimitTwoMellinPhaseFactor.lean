import Nuttall.LimitTwoMellinActualSaddle
import Nuttall.LimitTwoMellinContourTail
import Nuttall.LimitTwoGammaSectorShift

/-! Exact extraction of the phase and of the scalar leading amplitude
from the physical frozen integrand, before contour integration. -/
namespace Nuttall.LimitTwo

open Complex Filter Set

noncomputable def mellinModePhaseCoordinate (a : ℕ) (Z t : ℝ) : ℝ :=
  Real.log (Z*Real.exp (4*t)/((a:ℝ)*(2/Real.pi)))

/-- The factor multiplying the scaled exponential in the actual
integrand. It does not include the factor a from the contour measure. -/
noncomputable def mellinLocalAmplitude (a : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  -(z+(a:ℂ)⁻¹)/8*(Real.sqrt (2*Real.pi):ℂ)*
    Complex.exp ((3/4:ℂ)*Complex.log (-z/4)-
      ((Real.log (2/Real.pi):ℂ)+(x:ℂ))/4+
      gammaSectorStirlingShiftRemainder ((a:ℂ)*(-z/4)) (5/4))

private theorem mellinMode_log_coordinate {a : ℕ} {Z : ℝ} (ha : 0<a) (hZ : 0<Z) (t : ℝ) :
    Real.log Z+4*t = Real.log (a:ℝ)+Real.log (2/Real.pi)+mellinModePhaseCoordinate a Z t := by
  have hA : (0:ℝ)<a := by exact_mod_cast ha
  have hK : 0<(2/Real.pi:ℝ) := by positivity [Real.pi_pos]
  unfold mellinModePhaseCoordinate
  rw [Real.log_div (mul_ne_zero hZ.ne' (Real.exp_ne_zero _)) (mul_ne_zero hA.ne' hK.ne'),
    Real.log_mul hZ.ne' (Real.exp_ne_zero _),Real.log_mul hA.ne' hK.ne',Real.log_exp]
  ring

/-- Exact local phase factorization of the actual Mellin integrand.
The Stirling offset and the full finite inverse symbol are not absorbed
into an unspecified error term. -/
theorem frozenMellinIntegrand_eq_local_phase {S : Finset ℕ} {q a : ℕ} (ha : 0<a)
    {Z : ℝ} (hZ : 0<Z) (t : ℝ) {z : ℂ} (hz : z≠0) {η : ℝ} (hη : 0<η) (hη₁ : η≤1)
    (hSector : (2*η-1)*‖(a:ℂ)*(-z/4)‖ ≤ ((a:ℂ)*(-z/4)).re)
    (hLarge : max 1 (2*(5/4:ℝ)) ≤ ‖(a:ℂ)*(-z/4)‖) :
    let x := mellinModePhaseCoordinate a Z t
    frozenMellinIntegrand S q a t Z ((a:ℂ)*z) =
      Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
      frozenThetaInverseSymbol S q t ((a:ℂ)*z)*Complex.exp ((a:ℂ)*mellinBasePhase z x)*
      mellinLocalAmplitude a z x := by
  intro x
  let w := (a:ℂ)*(-z/4)
  let s : ℝ := 5/4
  let B : ℝ := 2/Real.pi
  have hAr : 0 < (a:ℝ) := by exact_mod_cast ha
  have hA : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hB : 0 < B := by unfold B; positivity [Real.pi_pos]
  have hw₀ : w ≠ 0 := mul_ne_zero hA (div_ne_zero (neg_ne_zero.mpr hz) (by norm_num))
  have hK : -z/4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) (by norm_num)
  have HG : Complex.Gamma ((5-(a:ℂ)*z)/4) = (Real.sqrt (2*Real.pi):ℂ)*
      Complex.exp ((w+(s:ℂ)-1/2)*Complex.log w-w+gammaSectorStirlingShiftRemainder w s) := by
    rw [show (5-(a:ℂ)*z)/4=w+(s:ℂ) by unfold w s; norm_num; ring]
    exact (Gamma_pos_shift_eq_sectorStirling hη hη₁ hSector hw₀ (by norm_num) hLarge).1
  have hLW : Complex.log w = (Real.log (a:ℝ):ℂ)+Complex.log (-z/4) := by
    unfold w
    exact Complex.log_ofReal_mul hAr hK
  have hLB : Complex.log (-z/(mellinSaddleHeight:ℂ)) =
      -(Real.log B:ℂ)+Complex.log (-z/4) := by
    have E : -z/(mellinSaddleHeight:ℂ) = ((B⁻¹:ℝ):ℂ)*(-z/4) := by
      unfold B mellinSaddleHeight
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [E,Complex.log_ofReal_mul (inv_pos.mpr hB) hK,Real.log_inv,Complex.ofReal_neg]
  have Htime : (Real.log Z:ℂ)+4*(t:ℂ)=
      (Real.log (a:ℝ):ℂ)+(Real.log B:ℂ)+(x:ℂ) := by
    exact_mod_cast mellinMode_log_coordinate ha hZ t
  have hPow : ((a:ℂ)*z)^a =
      Complex.exp ((a:ℂ)*((Real.log (a:ℝ):ℂ)+Complex.log z)) := by
    rw [Complex.exp_nat_mul,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hAr,
      Complex.exp_log hz,Complex.ofReal_natCast]
  have hZlog : Complex.log (Z:ℂ) = (Real.log Z:ℂ) := (Complex.ofReal_log hZ.le).symm
  have hAexp : (a:ℂ) = Complex.exp (Real.log (a:ℝ):ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log hAr,Complex.ofReal_natCast]
  have hLin : -(1+(a:ℂ)*z)/8 = (a:ℂ)*(-(z+(a:ℂ)⁻¹)/8) := by field_simp; ring
  unfold frozenMellinIntegrand mellinModeFactor mellinLocalAmplitude
  rw [hPow,HG,hLW,hLin,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne'),hZlog]
  change _ = Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
    frozenThetaInverseSymbol S q t ((a:ℂ)*z)*Complex.exp ((a:ℂ)*mellinBasePhase z x)*
    (-(z+(a:ℂ)⁻¹)/8*(Real.sqrt (2*Real.pi):ℂ)*
      Complex.exp ((3/4:ℂ)*Complex.log (-z/4)-((Real.log B:ℂ)+(x:ℂ))/4+
        gammaSectorStirlingShiftRemainder w s))
  let L₀ := (Real.log (a:ℝ):ℂ)
  let Lk := Complex.log (-z/4)
  let E := gammaSectorStirlingShiftRemainder w s
  have Hexp :
      (a:ℂ)*(L₀+Complex.log z)+L₀+
          ((w+(s:ℂ)-1/2)*(L₀+Lk)-w+E)+
          (Real.log Z:ℂ)*(((a:ℂ)*z-1)/4)+((a:ℂ)*z)*(t:ℂ) =
      ((a:ℂ)+3/2)*L₀+(t:ℂ)+(a:ℂ)*mellinBasePhase z x+
          ((3/4:ℂ)*Lk-((Real.log B:ℂ)+(x:ℂ))/4+E) := by
    unfold mellinBasePhase
    rw [hLB]
    have HZ : (Real.log Z:ℂ)=L₀+(Real.log B:ℂ)+(x:ℂ)-4*(t:ℂ) := by linear_combination Htime
    rw [HZ]
    unfold w s L₀ Lk
    push_cast
    ring
  have Hmul :
      Complex.exp ((a:ℂ)*(L₀+Complex.log z))*
      Complex.exp L₀*
      Complex.exp ((w+(s:ℂ)-1/2)*(L₀+Lk)-w+E)*
      Complex.exp ((Real.log Z:ℂ)*(((a:ℂ)*z-1)/4))*
      Complex.exp (((a:ℂ)*z)*(t:ℂ)) =
      Complex.exp (((a:ℂ)+3/2)*L₀+(t:ℂ))*Complex.exp ((a:ℂ)*mellinBasePhase z x)*
        Complex.exp ((3/4:ℂ)*Lk-((Real.log B:ℂ)+(x:ℂ))/4+E) := by
    simp_rw [← Complex.exp_add]
    exact congrArg Complex.exp Hexp
  -- Collect constant factors without changing either branch or the symbol.
  rw [← hAexp] at Hmul
  linear_combination (frozenThetaInverseSymbol S q t ((a:ℂ)*z)*
    (-(z+(a:ℂ)⁻¹)/8)*(Real.sqrt (2*Real.pi):ℂ))*Hmul


/-- The exact branch from (9.3) absorbs the physical inverse symbol,
with its value at the base saddle retained as normalization. -/
theorem eventually_frozenMellinIntegrand_eq_perturbed_phase_of_RR (T c : ℝ) (hc : 0<c)
    (hcw : c≤mellinSaddleHeight) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T, ∀ Z > (0:ℝ), ∀ z : ℂ, c≤|z.im| →
          ∀ {η : ℝ}, 0<η → η≤1 →
            let a := criticalWindowRadius q
            (2*η-1)*‖(a:ℂ)*(-z/4)‖ ≤ ((a:ℂ)*(-z/4)).re →
            max 1 (2*(5/4:ℝ)) ≤ ‖(a:ℂ)*(-z/4)‖ →
            let x := mellinModePhaseCoordinate a Z t
            frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z) =
              Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
              frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
              Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x z)*mellinLocalAmplitude a z x := by
  obtain ⟨D,hD,HD⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 0
  filter_upwards [HD,eventually_criticalFloor_bounds] with q HQ HF r hr hRR t ht Z hZ z hz η hη hη₁ a hSect hLarge x
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have ha₀ : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hz₀ : z≠0 := norm_pos_iff.mp (hc.trans_le (hz.trans (Complex.abs_im_le_norm z)))
  have hw : c≤|mellinBaseUpperSaddle.im| := by
    rw [mellinBaseUpperSaddle_im,abs_of_pos mellinSaddleHeight_pos]
    exact hcw
  have Hx := (HQ r hr hRR t ht z hz).1
  have Hx₀ := (HQ r hr hRR t ht mellinBaseUpperSaddle hw).1
  rw [frozenMellinIntegrand_eq_local_phase ha hZ t hz₀ hη hη₁ hSect hLarge,← Hx,← Hx₀]
  change _ = Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
    Complex.exp (thetaMellinCanonicalLog q t mellinBaseUpperSaddle)*
    Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x z)*mellinLocalAmplitude a z x
  have hExp : (a:ℂ)*mellinPerturbedPhase q t x z =
      (a:ℂ)*mellinBasePhase z x+thetaMellinCanonicalLog q t z-
        thetaMellinCanonicalLog q t mellinBaseUpperSaddle := by
    unfold mellinPerturbedPhase
    change (a:ℂ)*(mellinBasePhase z x+
      (thetaMellinCanonicalLog q t z-thetaMellinCanonicalLog q t mellinBaseUpperSaddle)/(a:ℂ)) = _
    field_simp
    ring
  rw [hExp]
  simp_rw [← Complex.exp_add]
  congr 1
  congr 1
  ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenMellinIntegrand_eq_local_phase
#print axioms Nuttall.LimitTwo.eventually_frozenMellinIntegrand_eq_perturbed_phase_of_RR
