import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIEndpointMultiplier
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointMultiplier
open scoped Interval

noncomputable section

/-- Uniform clearance on the signed exterior
strip, including the horizontal displacement
from a negative physical a. -/
theorem c32_exterior_denom_lower
    {u h : ℝ} {w : ℂ}
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hx : -(1/16:ℝ) ≤ w.re)
    (hy : 1 ≤ |w.im|)
    {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :

    (1/8:ℝ) ≤ ‖phaseDenom u h w s‖ := by

  have hu0 : 0 < u := by linarith

  by_cases H : 0 ≤ w.re

  · have hbase :=
      phaseDenom_endpoint_lower
        (A := w) (d := (1/4:ℝ))
        hu0 hh H
        (by linarith only [hu])
        (by linarith only [hy]) hs

    linarith only [hbase]

  · let A := cartPoint 0 w.im
    let ξ : ℂ := (w.re:ℂ)

    have hEq : A+ξ = w := by
      apply Complex.ext <;> simp [A,ξ]

    have hξ : ‖ξ‖ < (1/4:ℝ)/2 := by

      change ‖(w.re:ℂ)‖ < _

      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (le_of_not_ge H)]

      linarith only [hx]

    have hbase :=
      phaseDenom_disk_lower
        (A := A) (ξ := ξ)
        (d := (1/4:ℝ))
        hu0 hh
        (by simp [A])
        (by linarith only [hu])
        (by simpa [A] using
          (show (2:ℝ)*(1/4) ≤ |w.im| by
            linarith only [hy]))
        hξ hs

    rw [hEq] at hbase

    linarith only [hbase]

/-- Literal multiplier, without any phase-rate
or wing-decay hypothesis. -/
theorem c32_exterior_multiplier_cap
    {u h R e : ℝ} {w : ℂ}
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ e)
    (hx : -(1/16:ℝ) ≤ w.re)
    (hy : 1 ≤ |w.im|) :

    ‖phaseM u h R e w‖ ≤ 2/R+8*e := by

  have hw : 1 ≤ ‖w‖ :=
    hy.trans (Complex.abs_im_le_norm w)

  have hInv : ‖w⁻¹‖ ≤ 1 := by

    rw [norm_inv, ← one_div]

    simpa using
      one_div_le_one_div_of_le
        (show (0:ℝ) < 1 by norm_num) hw

  have hI :
      ‖∫ s in (0:ℝ)..1,
        (phaseDenom u h w s)⁻¹‖ ≤ 8 := by

    have H :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := 1)
        (C := (8:ℝ))
        (f := fun s =>
          (phaseDenom u h w s)⁻¹)
        (by
          intro s hs

          rw [uIoc_of_le (by norm_num)] at hs

          have hden :=
            c32_exterior_denom_lower
              hu hh hx hy
              (Ioc_subset_Icc_self hs)

          rw [norm_inv, ← one_div]

          have H :=
            one_div_le_one_div_of_le
              (show (0:ℝ) < 1/8 by norm_num)
              hden

          norm_num at H

          simpa only [one_div] using H)

    simpa using H

  unfold phaseM

  refine (norm_add_le _ _).trans ?_

  rw [norm_mul,norm_mul,
    Complex.norm_of_nonneg
      (show 0 ≤ 2/R by positivity),
    Complex.norm_of_nonneg he]

  calc
    _ ≤ (2/R)*1+e*8 :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          hInv (by positivity))
        (mul_le_mul_of_nonneg_left hI he)

    _ = _ := by ring

/-- Actual A16 saddle, both physical exterior
rays, every nonnegative horizontal shift. -/
theorem c32_physical_shifted_multiplier_cap
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    {σ t ξ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t)
    (hξ : 0 ≤ ξ) :

    let w :=
      exteriorPhaseRayPoint
        (S.a+ξ) S.b σ t

    ‖phaseM S.u S.h S.R e w‖ ≤ 10 := by

  intro w

  obtain ⟨ha,_,_,hb1,_,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hR1 : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  have hwre : w.re = S.a+ξ := by
    simp [w,exteriorPhaseRayPoint,Complex.mul_re]

  have hwim : |w.im| = S.b+t := by
    rcases hσ with H | H <;>
      simp [w,exteriorPhaseRayPoint,H,
        Complex.mul_im,
        abs_of_nonneg (add_nonneg S.b_pos.le ht)]
    rw [abs_of_nonpos (by linarith only [S.b_pos, ht] : -t + -S.b ≤ 0)]
    ring

  have hx : -(1/16:ℝ) ≤ w.re := by
    rw [hwre]
    linarith only [(abs_le.mp ha).1,hξ]

  have hy : 1 ≤ |w.im| := by
    rw [hwim]
    linarith only [hb1,ht]

  have H :=
    c32_exterior_multiplier_cap
      S.u_lower S.h_pos.le hR he hx hy

  have hRate : 2/S.R ≤ 2 :=
    (div_le_iff₀ hR).mpr
      (by linarith only [hR1])

  linarith only [H,hRate,he1]

end
end Nuttall.DeficitII
