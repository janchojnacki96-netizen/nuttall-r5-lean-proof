import Nuttall.DeficitIIFirstModeUpperDiskExteriorLabel
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
noncomputable section

/-- The actual stationary equation leaves room in the vertical bound.
The sharper 1/7 estimate, rather than the older 1/4 relaxation,
makes a positive-radius exterior disk possible. -/
theorem c98_actual_stationary_vertical_with_slack
    {e lam B : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    (he : 0 < e) (hB : 0 < B)
    (hz : (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖)
    (hH : ‖tempoSaddleH S.a S.b S.u S.h S.R e (z^2)-1‖ ≤ 1/16)
    (hEq : z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ)) :
    (5/7:ℝ)*B^2*e^2 ≤ (c18W S.a S.b z).im-S.b := by
  let H := tempoSaddleH S.a S.b S.u S.h S.R e (z^2)
  have heB : 0 < B*e := mul_pos hB he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos heB] at hz
  have hz' : ‖z‖ ≤ (16/7)*(B*e) := by linarith only [hz]
  have hErr : ‖z-((B*e:ℝ):ℂ)‖ ≤ (B*e)/7 := by
    have hh : ‖1-H‖ ≤ 1/16 := by rw [norm_sub_rev]; exact hH
    rw [show z-((B*e:ℝ):ℂ) = z*(1-H) by
          rw [← hEq]
          unfold H
          ring,
      norm_mul]
    exact (mul_le_mul hz' hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hre := (Complex.abs_re_le_norm _).trans hErr
  have him := (Complex.abs_im_le_norm _).trans hErr
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
  have hLo : (6/7)*(B*e) ≤ z.re := by linarith only [(abs_le.mp hre).1]
  have hRe2 := pow_le_pow_left₀ (by positivity : 0 ≤ (6/7)*(B*e)) hLo 2
  have hIm2 := pow_le_pow_left₀ (abs_nonneg z.im) him 2
  rw [sq_abs] at hIm2
  change _ ≤ (cartPoint S.a S.b+I*z^2).im-S.b
  have hzRe : (z^2).re = z.re*z.re-z.im*z.im :=
    (congrArg Complex.re (pow_two z)).trans (Complex.mul_re z z)
  rw [Complex.add_im,cartPoint_im,Complex.I_mul_im,hzRe]
  nlinarith only [hRe2,hIm2]

/-- A radius of order e^3 fits the actual upper cone. The auxiliary
B'=9B/8 is only a comparison parameter in C79; the saddle is unchanged. -/
theorem c98_upper_actual_disk_scalar_margin
    {a b e B r : ℝ} {w : ℂ}
    (he : 0 < e) (he₁ : e ≤ 1/48) (hB : 0 < B)
    (hr : r ≤ B^2*e^3/4)
    (hReLo : (3/2:ℝ)*B^2*e^3 ≤ w.re-a)
    (hReHi : w.re-a ≤ 3*B^2*e^3)
    (hV : (5/7:ℝ)*B^2*e^2 ≤ w.im-b) :
    let B' := (9/8:ℝ)*B
    a+r < w.re ∧ w.re-a+r ≤ 3*B'^2*e^3 ∧
      (B'^2/2)*e^2+r ≤ w.im-b := by
  intro B'
  have he3 : 0 < B^2*e^3 := by positivity
  have he2 : 0 ≤ B^2*e^2 := by positivity
  have hq := mul_le_mul_of_nonneg_right he₁ he2
  constructor
  · linarith only [hr,hReLo,he3]
  constructor
  · dsimp [B']
    nlinarith only [hr,hReHi,he3]
  · dsimp [B']
    nlinarith only [hq,hr,hV,he2]

end
end Nuttall.DeficitII
