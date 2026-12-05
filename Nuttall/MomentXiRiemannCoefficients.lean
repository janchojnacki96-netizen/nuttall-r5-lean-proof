import Nuttall.MomentXiThetaMellinCosh
import Nuttall.MomentXiPhiCoshSeries

namespace Nuttall

open Complex MeasureTheory Set

/-- Entire extension of the classical Riemann xi expression. -/
noncomputable def riemannXiRegularized (s : ℂ) : ℂ :=
  1/2 + s * (s-1) * completedRiemannZeta₀ s / 2

theorem riemannXiRegularized_eq_completed (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXiRegularized s = s*(s-1)*completedRiemannZeta s/2 := by
  rw [riemannXiRegularized, completedRiemannZeta_eq]
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [h,h0] <;> ring

/-- On the real line through the symmetry point, the series of
xi(1/2+w) is the entire even series with a_j = 8·4^j·beta_j. -/
theorem hasSum_riemannXiRegularized_even_moments (w : ℝ) :
    HasSum (fun j : ℕ => (((8*4^j *
      (∫ t in Ioi (0:ℝ), t^(2*j) * W5.Phi t) / ((2*j).factorial:ℝ)) * w^(2*j) : ℝ) : ℂ))
      (riemannXiRegularized (1/2+(w:ℂ))) := by
  have H := Complex.hasSum_ofReal.mpr (hasSum_momentXiPhi_cosh w)
  have he := momentXiPhi_eq_regularized_xi (1/2+w)
  rw [show (2:ℝ)*(1/2+w)-1 = 2*w by ring] at he
  rw [he] at H
  simpa only [riemannXiRegularized, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using H

#print axioms riemannXiRegularized_eq_completed
#print axioms hasSum_riemannXiRegularized_even_moments

end Nuttall
