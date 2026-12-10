import Nuttall.DeficitIAnalyticEndpointChart

namespace Nuttall.DeficitI.EndpointPhaseFTC

open Complex Set MeasureTheory Metric
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Interval

noncomputable section

/-- Identification of the locally normalized
lifted phase with the radial coefficient. -/
theorem lifted_phase_eq_radial
    {Φ H : ℂ → ℂ} {r : ℝ} {v : ℂ}
    (hr : 0 < r)
    (hv : v ∈ ball (0:ℂ) r)
    (hzero : Φ 0 = 0)
    (hder : ∀ z ∈ ball (0:ℂ) r,
      HasDerivAt Φ (2*z^2*H (z^2)) z)
    (hH : ContinuousOn H
      (ball (0:ℂ) (r^2))) :
    Φ v = liftedPhase H v := by

  let k : ℝ → ℂ :=
    fun t => (t:ℂ)^2*H ((t:ℂ)^2*v^2)

  have hscale (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      (t:ℂ)*v ∈ ball (0:ℂ) r := by

    have hn : ‖v‖ < r := by
      simpa [mem_ball, dist_eq_norm] using hv

    rw [mem_ball, dist_eq_norm,
      sub_zero, norm_mul,
      Complex.norm_of_nonneg ht.1]

    exact (mul_le_of_le_one_left
      (norm_nonneg v) ht.2).trans_lt hn

  have hsquare (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      (t:ℂ)^2*v^2 ∈ ball (0:ℂ) (r^2) := by

    have H' := hscale t ht
    rw [mem_ball, dist_eq_norm, sub_zero] at H'

    rw [← mul_pow, mem_ball, dist_eq_norm,
      sub_zero, norm_pow]

    nlinarith [mul_pos
      (sub_pos.mpr H')
      (show 0 < r+‖(t:ℂ)*v‖ by positivity)]

  have hc : ContinuousOn k (Icc (0:ℝ) 1) := by
    have hl : ContinuousOn
        (fun t : ℝ => (t:ℂ)^2*v^2)
        (Icc (0:ℝ) 1) := by fun_prop

    have hk : ContinuousOn
        (fun t : ℝ => (t:ℂ)^2)
        (Icc (0:ℝ) 1) := by fun_prop

    exact hk.mul (hH.comp hl hsquare)

  have hi : IntervalIntegrable
      (fun t => (2*v^3)*k t)
      volume 0 1 :=
    (hc.intervalIntegrable_of_Icc
      (by norm_num)).const_mul _

  have hd : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt
        (fun s : ℝ => Φ ((s:ℂ)*v))
        ((2*v^3)*k t) t := by

    intro t ht
    rw [uIcc_of_le
      (by norm_num : (0:ℝ) ≤ 1)] at ht

    have hl : HasDerivAt
        (fun s : ℝ => (s:ℂ)*v) v t := by
      simpa only [one_mul, id_eq, Complex.ofReal_one] using
        ((hasDerivAt_id t).ofReal_comp).mul_const v

    have hchain :=
      (hder ((t:ℂ)*v)
        (hscale t ht)).comp t hl

    have heq :
        (2*((t:ℂ)*v)^2*
          H (((t:ℂ)*v)^2))*v =
          (2*v^3)*k t := by
      unfold k
      rw [mul_pow]
      ring

    rw [heq] at hchain
    exact hchain

  have HFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      hd hi

  rw [intervalIntegral.integral_const_mul] at HFTC

  simp only [Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul,
    hzero, sub_zero] at HFTC

  unfold liftedPhase radialJ

  change Φ v = v^3*(2*∫ t in (0:ℝ)..1, k t)

  rw [← HFTC]
  ring

#print axioms lifted_phase_eq_radial

end

end Nuttall.DeficitI.EndpointPhaseFTC

