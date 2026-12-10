import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitI.CauchyInverseRoot

open Complex MeasureTheory Set Metric
open scoped Interval

noncomputable section

/-- One pole inside the unit circle, one outside.
The ordinary Cauchy formula suffices. -/
theorem circle_two_poles {r s : ℂ}
    (hr : ‖r‖ < 1)
    (hs : 1 < ‖s‖) :
    circleIntegral
      (fun z : ℂ => (z-r)⁻¹ * (z-s)⁻¹)
      0 1 =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (r-s)⁻¹ := by
  have hD : DifferentiableOn ℂ
      (fun z : ℂ => (z-s)⁻¹)
      (closedBall 0 1) := by
    intro z hz
    have hnorm : ‖z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm]
        using hz
    have hn : z-s ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hnorm
      linarith
    have hd : DifferentiableAt ℂ
        (fun z : ℂ => z-s) z := by
      fun_prop
    exact (hd.inv hn).differentiableWithinAt

  have hr' : r ∈ ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm]
      using hr

  simpa only [smul_eq_mul] using
    hD.circleIntegral_sub_inv_smul hr'

private theorem circle_add_inv (θ : ℝ) :
    circleMap 0 1 θ +
      (circleMap 0 1 θ)⁻¹ =
        2 * (Real.cos θ : ℂ) := by
  simp only [circleMap_zero, Complex.ofReal_one,
    one_mul, Complex.ofReal_cos, Complex.cos,
    neg_mul, Complex.exp_neg]
  <;> ring

/-- Exact angular integral for the straight slit.
The two roots specify the normalized branch. -/
theorem straight_slit_angular_integral
    {r s : ℂ}
    (hr : ‖r‖ < 1)
    (hs : 1 < ‖s‖)
    (hrs : r*s = 1) :
    (∫ θ : ℝ in 0..Real.pi,
      ((r+s)/2 - (Real.cos θ : ℂ))⁻¹) =
      (Real.pi : ℂ) / ((s-r)/2) := by
  let w : ℂ := (r+s)/2
  let F : ℝ → ℂ :=
    fun θ => (w-(Real.cos θ : ℂ))⁻¹

  have hpoint (θ : ℝ) :
      w-(Real.cos θ : ℂ) ≠ 0 ∧
      deriv (circleMap 0 1) θ •
        ((circleMap 0 1 θ-r)⁻¹ *
          (circleMap 0 1 θ-s)⁻¹) =
        (-Complex.I/2)*F θ := by
    let u : ℂ := circleMap 0 1 θ

    have hn : ‖u‖ = 1 := by simp [u]
    have hu : u ≠ 0 := by
      intro he
      simp [he] at hn

    have hrn : u-r ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hn
      linarith

    have hsn : u-s ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hn
      linarith

    have hsum : u+u⁻¹ =
        2*(Real.cos θ : ℂ) :=
      circle_add_inv θ

    have hsq : u*u+1 =
        u*(2*(Real.cos θ : ℂ)) := by
      calc
        _ = u*(u+u⁻¹) := by
          rw [mul_add, mul_inv_cancel₀ hu]
        _ = _ := by rw [hsum]

    have hfactor :
        (u-r)*(u-s) =
          (-2 : ℂ)*u*(w-(Real.cos θ : ℂ)) := by
      calc
        _ = u*u+r*s-u*(r+s) := by ring
        _ = u*u+1-u*(r+s) := by rw [hrs]
        _ = _ := by
          rw [hsq]
          dsimp [w]
          ring

    have hw : w-(Real.cos θ : ℂ) ≠ 0 := by
      intro he
      rw [he, mul_zero] at hfactor
      exact (mul_ne_zero hrn hsn) hfactor

    refine ⟨hw, ?_⟩
    rw [deriv_circleMap, smul_eq_mul]
    change u*Complex.I*((u-r)⁻¹*(u-s)⁻¹) =
      (-Complex.I/2)*(w-(Real.cos θ : ℂ))⁻¹

    have hinv :
        (u-r)⁻¹*(u-s)⁻¹ =
          ((u-r)*(u-s))⁻¹ := by
      field_simp [hrn, hsn] <;> ring

    rw [hinv, hfactor]
    field_simp [hu, hw] <;> ring

  have hc : Continuous F := by
    have h : Continuous
        (fun θ : ℝ => w-(Real.cos θ : ℂ)) :=
      by fun_prop
    exact h.inv₀ (fun θ => (hpoint θ).1)

  have hfull :
      circleIntegral
        (fun z : ℂ => (z-r)⁻¹*(z-s)⁻¹)
        0 1 =
      (-Complex.I/2) *
        (∫ θ in 0..2*Real.pi, F θ) := by
    rw [circleIntegral,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    exact (hpoint θ).2

  have hreflect :
      (∫ θ in Real.pi..2*Real.pi, F θ) =
        ∫ θ in 0..Real.pi, F θ := by
    have H :=
      intervalIntegral.integral_comp_sub_left
        (f := F) (a := 0) (b := Real.pi)
        (2*Real.pi)
    have H' :
        (∫ θ in 0..Real.pi,
          F (2*Real.pi-θ)) =
        ∫ θ in Real.pi..2*Real.pi, F θ := by
      simpa only [sub_zero,
        show 2*Real.pi-Real.pi =
          Real.pi by ring] using H
    simpa only [F, Real.cos_two_pi_sub]
      using H'.symm

  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 Real.pi)
      (hc.intervalIntegrable Real.pi (2*Real.pi))

  rw [hreflect] at hadd

  have H := hfull.symm.trans
    (circle_two_poles hr hs)

  rw [← hadd] at H

  have hne : r-s ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [hh] at hr
    linarith

  have hne' : s-r ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp hne).symm

  change (∫ θ in 0..Real.pi, F θ) =
    (Real.pi : ℂ)/((s-r)/2)

  apply mul_left_cancel₀
    (neg_ne_zero.mpr Complex.I_ne_zero)

  calc
    _ = (-Complex.I/2) *
        ((∫ θ in 0..Real.pi, F θ) +
          (∫ θ in 0..Real.pi, F θ)) := by ring
    _ = _ := H
    _ = _ := by
      field_simp [hne, hne'] <;> ring

#print axioms circle_two_poles
#print axioms straight_slit_angular_integral

end

end Nuttall.DeficitI.CauchyInverseRoot
