import Nuttall.DeficitIMellinWeight
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic

/-!
Exact elementary factor identifications on the physical Mellin
half-plane. No Wronskian, Mellin inversion, or weight approximation
is used here.
-/
namespace Nuttall.DeficitI

open Complex

noncomputable section

set_option autoImplicit false

/-- The literal sum in the raw Mellin weight is the Riemann zeta
factor in the region where both are represented by a convergent
Dirichlet series. -/
theorem mellinZ_eq_riemannZeta {z : ℂ} (hz : 1<z.re) :
    mellinZ z = riemannZeta ((1+z)/2) := by
  have hs : 1<((1+z)/2).re := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    simp only [Complex.add_re,Complex.one_re]
    linarith only [hz]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  unfold mellinZ
  apply tsum_congr
  intro n
  have he : -(1+z)/2 = -((1+z)/2) := by ring
  simp only [dirichletTerm,Nat.cast_add,Nat.cast_one,he,Complex.cpow_neg,one_div]

/-- Specialize the literal zeta sum and principal logarithms/powers
to the same point in the physical outer-weight half-plane. -/
theorem physical_mellin_zeta_log_cpow {d : ℝ} {w : ℂ}
    (hd : 0<d) (hw : 128≤d*w.re) (s : ℂ) :
    0<w.re ∧
    mellinZ ((d:ℂ)*w) = riemannZeta ((1+(d:ℂ)*w)/2) ∧
    Complex.log ((d:ℂ)*w) = (Real.log d:ℂ)+Complex.log w ∧
    (((d:ℂ)*w)^s) = ((d:ℂ)^s)*w^s := by
  have hwpos : 0<w.re := by
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos hd.le h
    linarith only [hw,H]
  have hz : 1<((d:ℂ)*w).re := by
    have hRe : ((d:ℂ)*w).re=d*w.re := by simp [Complex.mul_re]
    rw [hRe]
    linarith only [hw]
  have hw₀ : w≠0 := by
    intro e
    rw [e,Complex.zero_re] at hwpos
    exact (lt_irrefl _ hwpos)
  have hd₀ : (d:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hlog := Complex.log_ofReal_mul hd hw₀
  refine ⟨hwpos,mellinZ_eq_riemannZeta hz,hlog,?_⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hd₀ hw₀),
    Complex.cpow_def_of_ne_zero hd₀,Complex.cpow_def_of_ne_zero hw₀,
    hlog,Complex.ofReal_log hd.le,add_mul,Complex.exp_add]

end

#print axioms Nuttall.DeficitI.mellinZ_eq_riemannZeta
#print axioms Nuttall.DeficitI.physical_mellin_zeta_log_cpow

end Nuttall.DeficitI
