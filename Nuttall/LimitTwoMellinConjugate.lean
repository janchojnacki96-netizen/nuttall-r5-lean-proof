import Nuttall.LimitTwoMellinContourTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Conjugation of the exact physical Mellin integrand and matching
of the upper and lower vertical fragments. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory
open scoped Interval ComplexConjugate

theorem frozenThetaInverseSymbol_conj (S : Finset ℕ) (q : ℕ) (t : ℝ) (z : ℂ) :
    frozenThetaInverseSymbol S q t (conj z) =
      conj (frozenThetaInverseSymbol S q t z) := by
  unfold frozenThetaInverseSymbol
  rw [map_sum]
  simp only [map_mul,map_pow,map_inv₀,Complex.conj_ofReal]

theorem mellinModeFactor_conj {Z : ℝ} (hZ : 0<Z) (z : ℂ) :
    mellinModeFactor Z (conj z) = conj (mellinModeFactor Z z) := by
  have hLog : Complex.log (Z:ℂ) = (Real.log Z:ℂ) := (Complex.ofReal_log hZ.le).symm
  unfold mellinModeFactor
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hZ.ne'),hLog,
    map_mul,map_div₀,map_neg,map_add,map_sub,map_one,map_ofNat,
    ← Complex.Gamma_conj,← Complex.exp_conj,Complex.conj_ofReal]

theorem frozenMellinIntegrand_conj (S : Finset ℕ) (q a : ℕ) (t : ℝ) {Z : ℝ} (hZ : 0<Z) (z : ℂ) :
    frozenMellinIntegrand S q a t Z (conj z) = conj (frozenMellinIntegrand S q a t Z z) := by
  unfold frozenMellinIntegrand
  rw [frozenThetaInverseSymbol_conj,mellinModeFactor_conj hZ]
  simp only [map_mul,map_pow,← Complex.exp_conj,Complex.conj_ofReal]

/-- Reflection of the interval preserves the sign in the upgoing
vertical coordinate dy. The extra I from dz is separate. -/
theorem frozenMellin_vertical_conj (S : Finset ℕ) (q a : ℕ) (t : ℝ) {Z : ℝ} (hZ : 0<Z)
    (σ lo hi : ℝ) :
    mellinVertical (frozenMellinIntegrand S q a t Z) σ (-hi) (-lo) =
      conj (mellinVertical (frozenMellinIntegrand S q a t Z) σ lo hi) := by
  let f := frozenMellinIntegrand S q a t Z
  unfold mellinVertical
  rw [← intervalIntegral.integral_comp_neg (fun y : ℝ => f ((σ:ℂ)+(y:ℂ)*Complex.I)),
    ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro y hy
  have H : (σ:ℂ)+((-y:ℝ):ℂ)*Complex.I = conj ((σ:ℂ)+(y:ℂ)*Complex.I) := by
    simp [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]
  change f ((σ:ℂ)+((-y:ℝ):ℂ)*Complex.I) = conj (f ((σ:ℂ)+(y:ℂ)*Complex.I))
  rw [H]
  exact frozenMellinIntegrand_conj S q a t hZ _

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenMellin_vertical_conj
