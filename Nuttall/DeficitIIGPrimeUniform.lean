import Nuttall.DeficitIISaddlePrefactorLiteral
import Nuttall.DeficitIISaddleCurvature
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

/-- Two-sided bounds for the literal normalized
logarithmic derivative in Tempo (19).

The exact selected upper sheet is retained. -/
theorem d23_physical_gPrime_uniform
    {a b u h R e B K M C D : ℝ}
    {z : ℂ}
    (hB : 0 < B)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hb : 0 < b)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M) :

    let H := tempoSaddleH a b u h R e
    let x := (c18Params a b u h R e,z)
    let w := cartPoint a b+I*z^2

    b < w.im →
    a < w.re →

    ‖z‖ ≤ K*e →
    ‖H 0-1‖ ≤ C*e →
    |(H 0).im-e| ≤ D*e^2 →
    ‖H (z^2)-H 0‖ ≤ M*‖z^2‖ →

    z*H (z^2) = ((B*e : ℝ) : ℂ) →

    (C+M*K^2)*e ≤ 1/2 →
    K^2*e^2 ≤ b →

    d17G B x =
      ((e^2 : ℝ) : ℂ)*
        (I*deriv (tempoUpperG a b) w) ∧

    1/(24*B^2) ≤ ‖d17G B x‖ ∧
    ‖d17G B x‖ ≤ 9/(8*B^2) := by

  intro H x w htop hright hz hnear him
    hlocal hstation hsmall hgeom

  have hz0 : z ≠ 0 := by
    intro hz'
    rw [hz',zero_mul] at hstation
    exact (Complex.ofReal_ne_zero.mpr
      (mul_pos hB he).ne') hstation.symm

  let V := H (z^2)
  let T : ℂ := 2*(b : ℂ)+z^2

  -- D14 multiplier estimate.
  have hlocal' : ‖H (z^2)-H 0‖ ≤ M*‖z‖^2 := by
    simpa only [norm_pow] using hlocal
  have hmul :=
    tempoSaddle_multiplier_at_saddle
      he.le he1 hK hM hz hlocal' hnear him

  have hV : ‖V-1‖ ≤ 1/2 :=
    hmul.1.trans hsmall

  have hVlo : (1/2 : ℝ) ≤ ‖V‖ := by
    have H' := norm_sub_le V (V-1)
    rw [show V-(V-1)=1 by ring,norm_one] at H'
    linarith only [H',hV]

  have hVhi : ‖V‖ ≤ (3/2 : ℝ) := by
    have H' := norm_add_le (V-1) (1 : ℂ)
    rw [show V-1+1=V by ring,norm_one] at H'
    linarith only [H',hV]

  have hV2lo : (1/4 : ℝ) ≤ ‖V‖^2 := by
    have H' := pow_le_pow_left₀
      (by norm_num : (0 : ℝ) ≤ 1/2) hVlo 2
    nlinarith only [H']

  have hV2hi : ‖V‖^2 ≤ (9/4 : ℝ) := by
    have H' := pow_le_pow_left₀
      (norm_nonneg V) hVhi 2
    nlinarith only [H']

  -- Actual geometric denominator.
  have hz2 : ‖z^2‖ ≤ b := by
    rw [norm_pow]
    calc
      _ ≤ (K*e)^2 :=
        pow_le_pow_left₀ (norm_nonneg z) hz 2
      _ = K^2*e^2 := by ring
      _ ≤ b := hgeom

  have hbNorm : ‖2*(b : ℂ)‖ = 2*b := by
    norm_num [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hb]

  have hTlo : b ≤ ‖T‖ := by
    have H' := norm_sub_le T (z^2)
    rw [show T-z^2=2*(b : ℂ) by
      dsimp [T]; ring,hbNorm] at H'
    linarith only [H',hz2]

  have hThi : ‖T‖ ≤ 3*b := by
    have H' := norm_add_le
      (2*(b : ℂ)) (z^2)
    rw [hbNorm] at H'
    change ‖T‖ ≤ 2*b+‖z^2‖ at H'
    linarith only [H',hz2]

  have hTpos : 0 < ‖T‖ :=
    hb.trans_le hTlo

  have hTne : T ≠ 0 :=
    norm_ne_zero_iff.mp hTpos.ne'

  -- Exact D17 factor, without an asymptotic
  -- replacement of the physical multiplier.
  have hHs : d17Hs x = V :=
    tempoJointH_literal a b u h R e (z^2)

  have hGformula :
      d17G B x =
        (b : ℂ)*V^2/(2*(B : ℂ)^2*T) := by
    unfold d17G
    rw [hHs]
    simp [x,c18Params,T]

  -- Reuse the exact logarithmic derivative.
  have hg :=
    (tempoUpperG_hasDerivAt
      hb htop hright).deriv

  have hGid :
      d17G B x =
        ((e^2 : ℝ) : ℂ)*
          (I*deriv (tempoUpperG a b) w) := by

    have H' :=
      tempoSaddle_gPrime_scaled
        hB.ne' hz0
        (show 2*(b : ℂ)+z^2 ≠ 0 from hTne)
        (show w = cartPoint a b+I*z^2 from rfl)
        hstation hg

    rw [hGformula]
    exact H'.symm

  have hGnorm :
      ‖d17G B x‖ =
        b*‖V‖^2/(2*B^2*‖T‖) := by
    rw [hGformula]
    norm_num [norm_div,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hb,abs_of_pos hB]

  have hden : 0 < 2*B^2*‖T‖ := by
    positivity

  have h24 : 0 < 24*B^2 := by positivity
  have h8 : 0 < 8*B^2 := by positivity

  refine ⟨hGid,?_,?_⟩

  · rw [hGnorm]
    apply (div_le_div_iff₀ h24 hden).2

    have H' :=
      mul_le_mul_of_nonneg_left hV2lo hb.le

    have H'' : ‖T‖ ≤ 12*(b*‖V‖^2) := by
      nlinarith only [H',hThi]

    have H''' :=
      mul_le_mul_of_nonneg_left H''
        (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [H''']

  · rw [hGnorm]
    apply (div_le_div_iff₀ hden h8).2

    have H' :=
      mul_le_mul_of_nonneg_left hV2hi hb.le

    have H'' :
        4*(b*‖V‖^2) ≤ 9*‖T‖ := by
      nlinarith only [H',hTlo]

    have H''' :=
      mul_le_mul_of_nonneg_left H''
        (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [H''']

end
end Nuttall.DeficitII
