import Nuttall.DeficitIISaddleGaussianUpperPhysicalMass
import Nuttall.DeficitIISaddleAmplitudeErrorScale
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

/-- Bounded physical upper window: translate the center/edge clearances
into the fixed D74 amplitude budget, with no amplitude estimate assumed. -/
theorem d96_amplitude_on_literal_upper_window
    (q : ℕ) {e c b : ℝ} (w : ℂ)
    (hq : 0 < q) (he : 0 < e) (heSmall : e ≤ 1/16)
    (hc : 0 < c) (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3)
    (hScale : c13Scale (q:ℝ) ≤ e)
    (hx : c*e^3 ≤ w.re) (hxCap : w.re ≤ 1/4)
    (hLarge : 258 ≤ 4*(q:ℝ)*c*e^4)
    (hGap : b+c13Width (q:ℝ) < w.im)
    (hTop : w.im+c13Width (q:ℝ) < b+26*e^2) :
    ∀ u ∈ c12Window (c13Width (q:ℝ)),
      ‖c13Amplitude q e w u-w^(7/4:ℂ)‖ ≤ d74AmpCoeff 4 c*c13Scale (q:ℝ) := by
  have hxPos : 0 < w.re := (mul_pos hc (pow_pos he 3)).trans_le hx
  have hW : 0 ≤ c13Width (q:ℝ) := sq_nonneg _
  have hy : 0 < w.im := by linarith only [hGap,hW,hb₁]
  have hHeight : 1 ≤ w.im-c13Width (q:ℝ) := by linarith only [hGap,hb₁]
  have hNorm₀ : ‖w‖ ≤ w.re+w.im := by
    calc
      ‖w‖ = ‖(w.re:ℂ)+(w.im:ℂ)*I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(w.re:ℂ)‖ + ‖(w.im:ℂ)*I‖ := norm_add_le _ _
      _ = w.re+w.im := by
        simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxPos,abs_of_pos hy,norm_mul]
  have hSq : e^2 ≤ (1/16:ℝ)^2 := pow_le_pow_left₀ he.le heSmall 2
  have hNorm : ‖w‖+c13Width (q:ℝ) ≤ 4 := by
    nlinarith only [hTop,hNorm₀,hxCap,hb₃,hSq]
  exact d74_literal_amplitude_linear q e c 4 w hq he
    (heSmall.trans (by norm_num)) hc (by norm_num) hScale hx hLarge hNorm hHeight

end
end Nuttall.DeficitII
