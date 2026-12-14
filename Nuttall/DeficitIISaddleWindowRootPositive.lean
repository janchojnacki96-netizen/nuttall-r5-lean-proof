import Nuttall.DeficitIISaddleLocalWindow
import Nuttall.DeficitIISaddlePrefactorGerm
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt
import Nuttall.DeficitIILiteralGaussianApplication
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

/-- The selected local square root retains
positive real part throughout the actual
saddle disk. The sector is supplied by D32. -/
theorem d75_window_root_positive
    {z t : ℂ}
    (hzre : 0 < z.re)
    (hzsector : |z.im| ≤ z.re)
    (ht : t ∈ ball (z^2) (‖z‖^2/2)) :

    0 < (tempoSaddleWindowRoot z t).re := by

  have hz : z ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hzre
    exact (lt_irrefl _) hzre

  have hn : 0 < ‖z‖ :=
    norm_pos_iff.mpr hz

  have hnear :
      ‖t-z^2‖ < ‖z‖^2/2 := by

    simpa only [mem_ball,dist_eq_norm]
      using ht

  have hfrac :
      ‖(t-z^2)/z^2‖ < 1/2 := by

    rw [Complex.norm_div,Complex.norm_pow]

    apply (div_lt_iff₀ (pow_pos hn 2)).mpr

    linarith only [hnear]

  let p : ℂ := 1+(t-z^2)/z^2
  let U := tempoPrefactorRoot p

  have hp : 0 < p.re := by

    have J :=
      (Complex.abs_re_le_norm
        ((t-z^2)/z^2)).trans_lt hfrac

    change 0 < (1+(t-z^2)/z^2).re

    rw [Complex.add_re,Complex.one_re]

    linarith only [(abs_lt.mp J).1]

  have hslit : p ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl hp)

  have hUre : 0 < U.re :=
    tempoPrefactorRoot_re_pos hslit

  have hUsq : U^2 = p :=
    tempoPrefactorRoot_square
      (Complex.slitPlane_ne_zero hslit)

  have hUim : |U.im| < U.re := by

    have J := congrArg Complex.re hUsq

    rw [pow_two,Complex.mul_re] at J

    apply (sq_lt_sq₀
      (abs_nonneg _) hUre.le).mp

    rw [sq_abs]

    nlinarith only [J,hp]

  have hprod :
      z.im*U.im < z.re*U.re := by

    calc
      _ ≤ |z.im*U.im| :=
        le_abs_self _
      _ = |z.im| * |U.im| :=
        abs_mul _ _
      _ ≤ z.re*|U.im| :=
        mul_le_mul_of_nonneg_right
          hzsector (abs_nonneg _)
      _ < _ :=
        mul_lt_mul_of_pos_left hUim hzre

  change 0 < (z*U).re

  rw [Complex.mul_re]

  exact sub_pos.mpr hprod

/-- Exact vertical coordinate of the original
C13 window, without any saddle replacement. -/
theorem d75_vertical_local_coordinate
    (a b : ℝ) (z : ℂ) (u : ℝ) :

    c18LocalT a b
      (c13Vertical (c18W a b z) u) =
        z^2+(u:ℂ) := by

  unfold c18LocalT c13Vertical c18W

  rw [show
    cartPoint a b+I*z^2+I*(u:ℂ)-
      cartPoint a b =
        I*(z^2+(u:ℂ)) by ring]

  rw [← mul_assoc,
    show -I*I = 1 by
      rw [neg_mul,← pow_two,
        Complex.I_sq,neg_neg],
    one_mul]

end
end Nuttall.DeficitII
