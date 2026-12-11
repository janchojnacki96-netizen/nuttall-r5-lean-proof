import Nuttall.DeficitIMellinPhysicalFactorPrimitives
import Nuttall.DeficitIPhysicalMellinSchwarz
import Nuttall.DeficitIOuterLog
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex OuterLog OuterWeight
open scoped ComplexConjugate
noncomputable section

private theorem physical_gammaRatio_schwarz {v : ℂ} (hv : 0 < v.re) :
    gammaRatio (conj v) = conj (gammaRatio v) := by
  have ha : v.arg ≠ Real.pi := fun H =>
    (not_lt_of_ge hv.le) (Complex.arg_eq_pi_iff.mp H).1
  unfold gammaRatio
  have hΓ : conj v + ((5/4 : ℝ):ℂ) = conj (v+((5/4 : ℝ):ℂ)) := by simp [Complex.conj_ofNat]
  rw [hΓ, Complex.Gamma_conj, Complex.log_conj _ ha]
  simp only [map_mul, map_add, map_sub, map_div₀, map_one,
    Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.exp_conj]

/-- Schwarz symmetry of the actual principal physical logarithm on
the same Mellin half-plane, with no additive imaginary period. -/
theorem physical_weightLog_schwarz {d : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    weightLog d (conj w) = conj (weightLog d w) := by
  obtain ⟨hW,hRat,hZ,hGamma⟩ := physical_factor_data hd hw
  have hW' : 0 < w.re := (physical_mellin_zeta_log_cpow hd hw 0).1
  have hR (x : ℂ) (hx : ‖x-1‖ ≤ 1/2) : x.arg ≠ Real.pi := by
    have h : 1+(x-1) = x := by ring
    have hs := Complex.mem_slitPlane_of_norm_lt_one
      (show ‖x-1‖ < 1 by linarith only [hx])
    rw [h] at hs
    exact Complex.slitPlane_arg_ne_pi hs
  have Hrat : ratFactor d (conj w) = conj (ratFactor d w) := by
    simp [ratFactor, map_sub, map_mul, Complex.conj_inv]
  have hwC : 128 ≤ d*(conj w).re := by simpa using hw
  have Hscaled : (d:ℂ)*conj w = conj ((d:ℂ)*w) := by simp
  have Hz : zetaFactor d (conj w) = conj (zetaFactor d w) := by
    unfold zetaFactor
    rw [← (physical_mellin_zeta_log_cpow hd hwC 0).2.1,
      ← (physical_mellin_zeta_log_cpow hd hw 0).2.1, Hscaled, mellinZ_schwarz]
  have Hgam : gammaFactor d (conj w) = conj (gammaFactor d w) := by
    have hV : 0 < (((d:ℂ)*w)/4).re := by
      rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num, Complex.div_ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact div_pos (mul_pos hd hW') (by norm_num)
    unfold gammaFactor
    have H : (d:ℂ)*conj w/4 = conj ((d:ℂ)*w/4) := by
      rw [Hscaled]
      simp [Complex.conj_ofNat]
    rw [H, physical_gammaRatio_schwarz hV]
  unfold weightLog correctionLog
  rw [Hrat, Hz, Hgam, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hW),
    Complex.log_conj _ (hR _ hRat), Complex.log_conj _ (hR _ hZ),
    Complex.log_conj _ (hR _ hGamma)]
  simp only [map_add,map_mul,map_div₀,Complex.conj_ofNat]

/-- Both half-weight factors, needed in the actual F± matrices. -/
theorem physical_weightLog_half_exponentials_schwarz {d : ℝ} {w : ℂ}
    (hd : 0 < d) (hw : 128 ≤ d*w.re) :
    Complex.exp (weightLog d (conj w)/2) =
      conj (Complex.exp (weightLog d w/2)) ∧
    Complex.exp (-(weightLog d (conj w)/2)) =
      conj (Complex.exp (-(weightLog d w/2))) := by
  rw [physical_weightLog_schwarz hd hw]
  simp only [← Complex.exp_conj,map_div₀,map_neg,Complex.conj_ofNat,and_self]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_weightLog_schwarz
#print axioms Nuttall.DeficitI.physical_weightLog_half_exponentials_schwarz
