import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Nuttall.DeficitICauchyInverseRoot
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Sqrt

namespace Nuttall.DeficitI.StraightSlit

open Complex MeasureTheory Set
open Nuttall.DeficitI.CauchyInverseRoot
open scoped Interval

noncomputable section

def weightedDensity (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  F x / (Real.sqrt (1 - x^2) : ℂ)

/-- Antitone cosine substitution, including
the integrability of the singular density. -/
theorem cos_weighted_substitution
    {F : ℝ → ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi)
    (hF : IntervalIntegrable
      (fun t => F (Real.cos t)) volume a b) :
    IntervalIntegrable (weightedDensity F)
      volume (Real.cos b) (Real.cos a) ∧
    (∫ x in Real.cos b..Real.cos a,
      weightedDensity F x) =
      ∫ t in a..b, F (Real.cos t) := by
  have hd : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt Real.cos (-Real.sin t) t :=
    fun t _ => Real.hasDerivAt_cos t

  have hn : ∀ t ∈ Ioo (min a b) (max a b),
      -Real.sin t ≤ 0 := by
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact neg_nonpos.mpr
      (Real.sin_pos_of_pos_of_lt_pi
        (ha.trans_lt ht.1)
        (ht.2.trans_le hb)).le

  have heq : EqOn
      (fun t => -F (Real.cos t))
      (fun t => (-Real.sin t) •
        (weightedDensity F ∘ Real.cos) t)
      (uIoo a b) := by
    intro t ht
    rw [uIoo_of_le hab] at ht
    have hp := Real.sin_pos_of_pos_of_lt_pi
      (ha.trans_lt ht.1) (ht.2.trans_le hb)

    have hs :
        (Real.sin t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hp.ne'

    change -F (Real.cos t) =
      (-Real.sin t) •
        (F (Real.cos t) /
          (Real.sqrt (1-Real.cos t^2) : ℂ))

    rw [← Real.sin_sq t, Real.sqrt_sq hp.le,
      Complex.real_smul, Complex.ofReal_neg]

    field_simp [hs] <;> ring

  have hi :
      IntervalIntegrable
        (fun t => (-Real.sin t) •
          (weightedDensity F ∘ Real.cos) t)
        volume a b :=
    hF.neg.congr_uIoo heq

  have htarget :=
    (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
        (g := weightedDensity F)
        Real.continuous_cos.continuousOn hd hn).mp hi

  have hchange :=
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
        (g := weightedDensity F)
        Real.continuous_cos.continuousOn hd hn

  have he :=
    intervalIntegral.integral_congr_uIoo
      (μ := volume) heq

  have H := he.trans hchange
  rw [intervalIntegral.integral_neg] at H

  refine ⟨htarget.symm, ?_⟩
  rw [intervalIntegral.integral_symm
    (Real.cos a) (Real.cos b), ← H, neg_neg]

def slitDensity (w : ℂ) (x : ℝ) : ℂ :=
  weightedDensity (fun t : ℝ => (w-(t : ℂ))⁻¹) x

private theorem angular_continuous
    {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      δ ≤ ‖w-(x : ℂ)‖) :
    Continuous
      (fun t : ℝ => (w-(Real.cos t : ℂ))⁻¹) := by
  have hc : Continuous
      (fun t : ℝ => w-(Real.cos t : ℂ)) := by
    fun_prop
  apply hc.inv₀
  intro t he
  have H := hsep (Real.cos t)
    ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  rw [he, norm_zero] at H
  linarith

theorem slit_substitution
    {w : ℂ} {δ a b : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      δ ≤ ‖w-(x : ℂ)‖)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) :
    IntervalIntegrable (slitDensity w)
      volume (Real.cos b) (Real.cos a) ∧
    (∫ x in Real.cos b..Real.cos a,
      slitDensity w x) =
      ∫ t in a..b, (w-(Real.cos t : ℂ))⁻¹ := by
  exact cos_weighted_substitution
    (F := fun x : ℝ => (w-(x : ℂ))⁻¹)
    ha hab hb
    ((angular_continuous hδ hsep).intervalIntegrable a b)

/-- Quantitative cutoff estimate on any
angular subinterval of [0, π]. -/
theorem slit_cut_bound
    {w : ℂ} {δ a b : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      δ ≤ ‖w-(x : ℂ)‖)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) :
    ‖∫ x in Real.cos b..Real.cos a,
      slitDensity w x‖ ≤ (b-a)/δ := by
  rw [(slit_substitution hδ hsep ha hab hb).2]

  have H :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (C := 1/δ)
      (f := fun t : ℝ =>
        (w-(Real.cos t : ℂ))⁻¹)
      (fun t _ => by
        rw [norm_inv, ← one_div]
        exact one_div_le_one_div_of_le hδ
          (hsep (Real.cos t)
            ⟨Real.neg_one_le_cos t,
              Real.cos_le_one t⟩))

  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at H
  simpa [div_eq_mul_inv, mul_comm] using H

/-- Both endpoint tails, with the original
left-to-right orientation. -/
theorem slit_endpoint_tails
    {w : ℂ} {δ η : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      δ ≤ ‖w-(x : ℂ)‖)
    (hη : 0 ≤ η)
    (hηπ : η ≤ Real.pi/2) :
    ‖∫ x in Real.cos η..1,
      slitDensity w x‖ ≤ η/δ ∧
    ‖∫ x in (-1 : ℝ)..(-Real.cos η),
      slitDensity w x‖ ≤ η/δ := by
  constructor
  · simpa only [Real.cos_zero, sub_zero] using
      slit_cut_bound hδ hsep le_rfl hη
        (by linarith [Real.pi_pos] :
          η ≤ Real.pi)
  · have H := slit_cut_bound hδ hsep
      (a := Real.pi-η) (b := Real.pi)
      (by linarith [Real.pi_pos])
      (by linarith) le_rfl
    simpa only [Real.cos_pi, Real.cos_pi_sub,
      show Real.pi-(Real.pi-η)=η by ring]
      using H

/-- Complete straight-slit identity, with
T = (s-r)/2 selected by the inside root r. -/
theorem straight_slit_cauchy_identity
    {r s : ℂ} {δ : ℝ}
    (hr : ‖r‖ < 1)
    (hs : 1 < ‖s‖)
    (hrs : r*s = 1)
    (hδ : 0 < δ)
    (hsep : ∀ x ∈ Icc (-1 : ℝ) 1,
      δ ≤ ‖(r+s)/2-(x : ℂ)‖) :
    IntervalIntegrable
      (fun x => Complex.I * slitDensity ((r+s)/2) x)
      volume (-1) 1 ∧
    (∫ x in (-1 : ℝ)..1,
      Complex.I * slitDensity ((r+s)/2) x) /
      (2*(Real.pi : ℂ)*Complex.I) =
      (2*((s-r)/2))⁻¹ := by

  have H :=
    slit_substitution hδ hsep
      (a := 0) (b := Real.pi)
      le_rfl Real.pi_pos.le le_rfl

  rw [Real.cos_zero, Real.cos_pi] at H

  refine ⟨H.1.const_mul Complex.I, ?_⟩

  rw [intervalIntegral.integral_const_mul,
    H.2, straight_slit_angular_integral hr hs hrs]

  have hp : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have ht : s-r ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hs
    linarith

  field_simp [hp, ht, Complex.I_ne_zero] <;> ring

#print axioms cos_weighted_substitution
#print axioms slit_substitution
#print axioms slit_endpoint_tails
#print axioms straight_slit_cauchy_identity

end

end Nuttall.DeficitI.StraightSlit
