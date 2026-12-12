import Nuttall.DeficitIPhysicalPhaseAdapter
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! Exact upper vertical two-sheet phase algebra. The two imaginary
sheets are negative, so their principal logarithms add with -πi.
The upper normalization of ℓ therefore carries +λπi. -/
namespace Nuttall.DeficitI
open Complex Set PhysicalPhaseAdapter
noncomputable section

def upperVerticalPotential (C eps : ℝ) (w : ℂ) : ℂ :=
  2*Complex.log w-w-(eps:ℂ)*w*(Complex.log w-(C:ℂ))

def upperVerticalGConstant (a u h R lam eps : ℝ) : ℂ :=
  (((2/R-eps)*a-2*Real.log u+lam*(Real.log h+Real.log u)-2*eps*h:ℝ):ℂ) +
    ((lam*Real.pi:ℝ):ℂ)*I

theorem upperVertical_log_pairs
    {u h r s : ℝ} {w : ℂ} (hu : 0 < u) (hh : 0 < h)
    (hr : 0 < r) (hs : 0 < s) (hrs : r*s = h/u)
    (hprod : (1+(r:ℂ)*I)*(1+(s:ℂ)*I) = w/(u:ℂ))
    (hw : w ≠ 0) :
    Complex.log (1+(r:ℂ)*I)+Complex.log (1+(s:ℂ)*I) =
      Complex.log w-(Real.log u:ℂ) ∧
    Complex.log ((r:ℂ)*(-I))+Complex.log ((s:ℂ)*(-I)) =
      (Real.log h:ℂ)-(Real.log u:ℂ)-(Real.pi:ℂ)*I := by
  have hxr : (1+(r:ℂ)*I).re = 1 := by simp [Complex.mul_re]
  have hxs : (1+(s:ℂ)*I).re = 1 := by simp [Complex.mul_re]
  have hxr₀ : 1+(r:ℂ)*I ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hxr
    norm_num at hxr
  have hxs₀ : 1+(s:ℂ)*I ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hxs
    norm_num at hxs
  have har := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (1+(r:ℂ)*I).re by rw [hxr]; norm_num)))
  have has := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (1+(s:ℂ)*I).re by rw [hxs]; norm_num)))
  have ha : (1+(r:ℂ)*I).arg+(1+(s:ℂ)*I).arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [har.1,has.1],by linarith [har.2,has.2]⟩
  have hpl := (Complex.log_mul_eq_add_log_iff hxr₀ hxs₀).mpr ha
  have hwu : w = (u:ℂ)*(w/(u:ℂ)) := by
    field_simp [show (u:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hu.ne']
  have hdiv : w/(u:ℂ) ≠ 0 := div_ne_zero hw (Complex.ofReal_ne_zero.mpr hu.ne')
  have hlogw := (congrArg Complex.log hwu).trans (Complex.log_ofReal_mul hu hdiv)
  have hreal : Real.log r+Real.log s = Real.log h-Real.log u := by
    rw [← Real.log_mul hr.ne' hs.ne',hrs,Real.log_div hh.ne' hu.ne']
  constructor
  · rw [← hpl,hprod,hlogw]
    ring
  · rw [Complex.log_ofReal_mul hr (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_ofReal_mul hs (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I]
    have hCast : (Real.log r:ℂ)+(Real.log s:ℂ) = (Real.log h:ℂ)-(Real.log u:ℂ) := by
      exact_mod_cast hreal
    linear_combination hCast

theorem upperVertical_G_sum
    {a u h R lam eps C r s : ℝ} {w : ℂ}
    (hu : 0 < u) (hh : 0 < h) (hr : 0 < r) (hs : 0 < s)
    (hRS : r*s = h/u)
    (hprod : (1+(r:ℂ)*I)*(1+(s:ℂ)*I) = w/(u:ℂ))
    (hsum : (u:ℂ)*((r:ℂ)*(-I)+(s:ℂ)*(-I)) = (a:ℂ)-w)
    (hw : w ≠ 0) (hR : 2/R = 1+eps*(Real.log u+1-C)) :
    localG u h R lam eps w ((r:ℂ)*(-I)) +
      localG u h R lam eps w ((s:ℂ)*(-I)) =
      upperVerticalPotential C eps w + upperVerticalGConstant a u h R lam eps := by
  obtain ⟨hL,hP⟩ := upperVertical_log_pairs hu hh hr hs hRS hprod hw
  have hL' : Complex.log (1-(r:ℂ)*(-I))+Complex.log (1-(s:ℂ)*(-I)) =
      Complex.log w-(Real.log u:ℂ) := by simpa [sub_neg_eq_add] using hL
  have hRc : (2:ℂ)/(R:ℂ) = 1+(eps:ℂ)*((Real.log u:ℂ)+1-(C:ℂ)) := by
    exact_mod_cast hR
  unfold localG upperVerticalPotential upperVerticalGConstant
  push_cast
  linear_combination
    ((2:ℂ)/(R:ℂ)-(eps:ℂ))*hsum +
    (2-(eps:ℂ)*w)*hL' - (lam:ℂ)*hP - w*hRc

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.upperVertical_log_pairs
#print axioms Nuttall.DeficitI.upperVertical_G_sum
