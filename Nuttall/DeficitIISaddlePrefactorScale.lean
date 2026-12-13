import Nuttall.DeficitICurvedQuarterRoot
import Nuttall.DeficitIISaddleSecondDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot

noncomputable section

def tempoUpperG (a b : ℝ) (w : ℂ) : ℂ :=
  Complex.log (cutRatio a b w) / 4

/-- The selected quarter-root is the exponential
of the upper exterior logarithm. -/
theorem tempoUpperG_selected
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hw : b < w.im) :
    curvedGamma a b χ w =
      Complex.exp (tempoUpperG a b w) := by

  have hj : w ∉ oldSlit a b :=
    fun h => (not_lt_of_ge hw.le) h.2.2

  have hu : w ∉ betweenCuts a b χ :=
    fun h => (not_lt_of_ge hw.le) h.1.2

  rw [gamma_outside_cuts hb hj hu]
  rfl

theorem tempoUpperG_hasDerivAt
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hw : b < w.im)
    (hx : a < w.re) :
    HasDerivAt (tempoUpperG a b)
      (Complex.I * (b : ℂ) /
        (2 * (w - cartPoint a b) *
          (w - cartPoint a (-b)))) w := by

  let A := cartPoint a b
  let C := cartPoint a (-b)

  have hA : w - A ≠ 0 := by
    intro h
    have H := congrArg Complex.im h
    simp [A, Complex.sub_im] at H
    linarith

  have hC : w - C ≠ 0 := by
    intro h
    have H := congrArg Complex.im h
    simp [C, Complex.sub_im] at H
    linarith

  have hs : cutRatio a b w ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr
        (cutRatio_im_right hb (by linarith) hx).ne)

  have hd :=
    ((hasDerivAt_id' w).sub_const A).div
      ((hasDerivAt_id' w).sub_const C) hC

  have hlog := (hd.clog hs).div_const (4 : ℂ)

  change HasDerivAt (tempoUpperG a b)
    (((1 * (w - C) - (w - A) * 1) /
      (w - C) ^ 2) / ((w - A) / (w - C)) / 4)
    w at hlog

  have he :
      ((1 * (w - C) - (w - A) * 1) /
        (w - C) ^ 2) / ((w - A) / (w - C)) / 4 =
      Complex.I * (b : ℂ) /
        (2 * (w - A) * (w - C)) := by

    have hgap : A - C = 2 * Complex.I * (b : ℂ) := by
      simp [A, C, cartPoint]
      ring

    rw [show
      1 * (w - C) - (w - A) * 1 =
        A - C by ring, hgap]

    field_simp [hA, hC] <;> ring

  rwa [he] at hlog

/-- Remove the singular saddle coordinate from
the scaled model-kernel derivative. -/
theorem tempoSaddle_gPrime_scaled
    {a b B e : ℝ} {w z Hs gp : ℂ}
    (hB : B ≠ 0)
    (hz : z ≠ 0)
    (ht : 2 * (b : ℂ) + z ^ 2 ≠ 0)
    (hw : w = cartPoint a b + Complex.I * z ^ 2)
    (hstation : z * Hs = ((B * e : ℝ) : ℂ))
    (hgp :
      gp = Complex.I * (b : ℂ) /
        (2 * (w - cartPoint a b) *
          (w - cartPoint a (-b)))) :
    ((e ^ 2 : ℝ) : ℂ) * (Complex.I * gp) =
      (b : ℂ) * Hs ^ 2 /
        (2 * (B : ℂ) ^ 2 *
          (2 * (b : ℂ) + z ^ 2)) := by

  have hBc : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB

  have hstat :
      z * Hs = (B : ℂ) * (e : ℂ) := by
    simpa only [Complex.ofReal_mul] using hstation

  have he :
      (e : ℂ) = z * Hs / (B : ℂ) := by
    apply (eq_div_iff hBc).mpr
    rw [hstat]
    ring

  have h1 :
      w - cartPoint a b = Complex.I * z ^ 2 := by
    rw [hw]
    ring

  have h2 :
      w - cartPoint a (-b) =
        Complex.I * (2 * (b : ℂ) + z ^ 2) := by
    rw [hw]
    simp [cartPoint]
    ring

  rw [Complex.ofReal_pow, he, hgp, h1, h2]

  field_simp [hBc, hz, ht, Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The corresponding nonsingular Hessian scale,
using the exact derivative of D13e. -/
theorem tempoSaddle_hessian_scaled_exact
    {B e : ℝ} {z Hs Ht Q : ℂ}
    (hB : B ≠ 0)
    (hz : z ≠ 0)
    (hstation : z * Hs = ((B * e : ℝ) : ℂ))
    (hQ :
      Q = (Hs + 2 * z ^ 2 * Ht) /
        (2 * Complex.I * z)) :
    (e : ℂ) * Q =
      (Hs ^ 2 + 2 * z ^ 2 * Hs * Ht) /
        (2 * Complex.I * (B : ℂ)) := by

  have hBc : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB

  have hstat :
      z * Hs = (B : ℂ) * (e : ℂ) := by
    simpa only [Complex.ofReal_mul] using hstation

  have he : (e : ℂ) = z * Hs / (B : ℂ) := by
    apply (eq_div_iff hBc).mpr
    rw [hstat]
    ring

  rw [he, hQ]
  field_simp [hBc, hz, Complex.I_ne_zero] <;> ring

end

end Nuttall.DeficitII
