import Nuttall.DeficitIStraightSlit
import Mathlib.Analysis.Complex.RealDeriv

namespace Nuttall.DeficitI.VerticalSlit

open Complex MeasureTheory Set
open Nuttall.DeficitI.StraightSlit
open scoped Interval

noncomputable section

def verticalScale (b : ℝ) : ℂ :=
  (b : ℂ) * Complex.I

def verticalPoint (a b x : ℝ) : ℂ :=
  (a : ℂ) + verticalScale b * (x : ℂ)

def verticalPlus (b x : ℝ) : ℂ :=
  -(b : ℂ) * (Real.sqrt (1-x^2) : ℂ)

def verticalKernel (a b : ℝ) (w : ℂ)
    (x : ℝ) : ℂ :=
  deriv (verticalPoint a b) x /
    (verticalPlus b x *
      (verticalPoint a b x-w))

def rootGap (r s : ℂ) : ℝ :=
  (1-‖r‖)*(‖s‖-1)/2

theorem verticalPoint_hasDerivAt (a b x : ℝ) :
    HasDerivAt (verticalPoint a b)
      (verticalScale b) x := by
  have hd : HasDerivAt
      (fun y : ℝ => (y : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hl := (hd.const_mul (verticalScale b)).const_add (a : ℂ)
  change HasDerivAt (fun y : ℝ => (a : ℂ) + verticalScale b * (y : ℂ))
    (verticalScale b) x
  rwa [mul_one] at hl

theorem verticalPlus_transport (b x : ℝ) :
    verticalPlus b x =
      verticalScale b *
        (Complex.I *
          (Real.sqrt (1-x^2) : ℂ)) := by
  unfold verticalPlus verticalScale
  symm
  calc
    _ = (b : ℂ) *
        (Complex.I * Complex.I) *
          (Real.sqrt (1-x^2) : ℂ) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem rootGap_pos {r s : ℂ}
    (hr : ‖r‖ < 1) (hs : 1 < ‖s‖) :
    0 < rootGap r s := by
  unfold rootGap
  exact div_pos
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hs))
    (by norm_num)

private theorem unitLift_data {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      z*z+1 = z*(2*(x : ℂ)) := by
  have hp := mul_nonneg
    (sub_nonneg.mpr hx.2)
    (show 0 ≤ 1+x by linarith [hx.1])

  have hx2 : 0 ≤ 1-x^2 := by
    nlinarith only [hp]

  have hsq := Real.sq_sqrt hx2

  let z : ℂ := ⟨x, Real.sqrt (1-x^2)⟩
  have hn : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x*x +
      Real.sqrt (1-x^2) *
        Real.sqrt (1-x^2) = 1
    nlinarith only [hsq]

  have hz : ‖z‖ = 1 := by
    calc
      ‖z‖ = Real.sqrt (‖z‖^2) :=
        (Real.sqrt_sq (norm_nonneg z)).symm
      _ = 1 := by rw [hn, Real.sqrt_one]

  refine ⟨z, hz, ?_⟩
  apply Complex.ext <;>
    simp [z, Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [hsq]

/-- The separation hypothesis of StraightSlit
is derived from the inside/outside root pair. -/
theorem root_separation {r s : ℂ}
    (hs : 1 < ‖s‖)
    (hrs : r*s = 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    rootGap r s ≤ ‖(r+s)/2-(x : ℂ)‖ := by

  obtain ⟨z, hz, hzpoly⟩ := unitLift_data hx

  have hf :
      (z-r)*(z-s) =
        (2 : ℂ)*z*((x : ℂ)-(r+s)/2) := by
    calc
      _ = z*z+r*s-z*(r+s) := by ring
      _ = z*z+1-z*(r+s) := by rw [hrs]
      _ = _ := by rw [hzpoly]; ring

  have hL : 1-‖r‖ ≤ ‖z-r‖ := by
    have H := norm_add_le (z-r) r
    rw [sub_add_cancel, hz] at H
    linarith

  have hR : ‖s‖-1 ≤ ‖z-s‖ := by
    have H := norm_add_le (s-z) z
    rw [sub_add_cancel, hz,
      norm_sub_rev s z] at H
    linarith

  have hm := mul_le_mul hL hR
    (sub_nonneg.mpr hs.le) (norm_nonneg _)

  have H := congrArg (fun z : ℂ => ‖z‖) hf
  simp only [norm_mul, Complex.norm_two,
    hz, mul_one] at H
  rw [norm_sub_rev (x : ℂ) ((r+s)/2)] at H

  unfold rootGap
  linarith only [hm, H]

theorem vertical_separation
    {a b : ℝ} {r s : ℂ}
    (hb : 0 < b)
    (hs : 1 < ‖s‖) (hrs : r*s = 1)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    b * rootGap r s ≤
      ‖(a : ℂ) + verticalScale b*((r+s)/2) -
        verticalPoint a b x‖ := by

  rw [show
    (a : ℂ) + verticalScale b*((r+s)/2) -
      verticalPoint a b x =
      verticalScale b*((r+s)/2-(x : ℂ)) by
        unfold verticalPoint
        ring]

  have hn : ‖verticalScale b‖ = b := by
    rw [verticalScale, norm_mul,
      Complex.norm_of_nonneg hb.le,
      Complex.norm_I, mul_one]

  rw [norm_mul, hn]
  exact mul_le_mul_of_nonneg_left
    (root_separation hs hrs hx) hb.le

private theorem verticalKernel_eq
    {a b x : ℝ} {u : ℂ}
    (hb : 0 < b)
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : u-(x : ℂ) ≠ 0) :
    verticalKernel a b
      ((a : ℂ)+verticalScale b*u) x =
      (verticalScale b)⁻¹ *
        (Complex.I * slitDensity u x) := by

  have hp := mul_pos
    (sub_pos.mpr hx.2)
    (show 0 < 1+x by linarith [hx.1])

  have hq : 0 < 1-x^2 := by
    nlinarith only [hp]

  have hq0 :
      (Real.sqrt (1-x^2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr hq).ne'

  have hb0 : (b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hb.ne'

  have hd : (x : ℂ)-u ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp hu).symm

  have H :
      verticalPoint a b x -
        ((a : ℂ)+verticalScale b*u) =
        verticalScale b*((x : ℂ)-u) := by
    unfold verticalPoint
    ring

  unfold verticalKernel
  rw [(verticalPoint_hasDerivAt a b x).deriv, H]
  unfold verticalPlus verticalScale
    slitDensity weightedDensity

  field_simp [hb0, Complex.I_ne_zero,
    hq0, hu, hd] <;> ring

/-- Exact vertical Cauchy identity with
the normalized branch selected by r and s.
No separation or integrability is assumed. -/
theorem vertical_cauchy_identity
    {a b : ℝ} {r s : ℂ}
    (hb : 0 < b)
    (hr : ‖r‖ < 1)
    (hs : 1 < ‖s‖)
    (hrs : r*s = 1) :
    let w := (a : ℂ) +
      verticalScale b*((r+s)/2)
    let T := verticalScale b*((s-r)/2)
    IntervalIntegrable (verticalKernel a b w)
      volume (-1) 1 ∧
    (∫ x in (-1 : ℝ)..1,
      verticalKernel a b w x) /
      (2*(Real.pi : ℂ)*Complex.I) =
      (2*T)⁻¹ := by

  intro w T

  have hδ := rootGap_pos hr hs

  have hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      rootGap r s ≤ ‖(r+s)/2-(x : ℂ)‖ :=
    fun x hx => root_separation hs hrs hx

  obtain ⟨hi, hint⟩ :=
    straight_slit_cauchy_identity
      hr hs hrs hδ hsep

  have he : EqOn
      (fun x => (verticalScale b)⁻¹ *
        (Complex.I * slitDensity ((r+s)/2) x))
      (verticalKernel a b w)
      (uIoo (-1 : ℝ) 1) := by
    intro x hx
    rw [uIoo_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)] at hx

    have hn : (r+s)/2-(x : ℂ) ≠ 0 := by
      intro H
      have hh := hsep x ⟨hx.1.le, hx.2.le⟩
      rw [H, norm_zero] at hh
      linarith

    exact (verticalKernel_eq hb hx hn).symm

  refine ⟨(hi.const_mul
    (verticalScale b)⁻¹).congr_uIoo he, ?_⟩

  rw [← intervalIntegral.integral_congr_uIoo
    (μ := volume) he,
    intervalIntegral.integral_const_mul,
    mul_div_assoc, hint]

  have hc : verticalScale b ≠ 0 :=
    mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hb.ne')
      Complex.I_ne_zero

  have hsr : s-r ≠ 0 := by
    intro H
    rw [sub_eq_zero.mp H] at hs
    linarith

  dsimp [T]
  field_simp [hc, hsr] <;> ring

#print axioms verticalPoint_hasDerivAt
#print axioms verticalPlus_transport
#print axioms root_separation
#print axioms vertical_separation
#print axioms vertical_cauchy_identity

end

end Nuttall.DeficitI.VerticalSlit
