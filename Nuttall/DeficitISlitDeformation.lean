import Nuttall.DeficitIVerticalSlit
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace Nuttall.DeficitI.SlitDeformation

open Complex MeasureTheory Set
open Nuttall.DeficitI.VerticalSlit
open scoped Interval

noncomputable section

/-! Block 1: the normalized root pair. -/

private theorem unit_root_on_slit
    {u r s : ℂ}
    (hsum : r+s = 2*u)
    (hrs : r*s = 1)
    (hr : ‖r‖ = 1) :
    ∃ x ∈ Icc (-1 : ℝ) 1, u = (x : ℂ) := by
  have hr0 : r ≠ 0 := by
    intro e
    rw [e, zero_mul] at hrs
    exact zero_ne_one hrs

  have hinv : s = r⁻¹ := by
    apply mul_left_cancel₀ hr0
    rw [hrs, mul_inv_cancel₀ hr0]

  have hn : Complex.normSq r = 1 := by
    rw [Complex.normSq_eq_norm_sq, hr] <;>
      norm_num

  have hRe : s.re = r.re := by
    rw [hinv, Complex.inv_re, hn, div_one]

  have hIm : s.im = -r.im := by
    rw [hinv, Complex.inv_im, hn, div_one]

  have Hre := congrArg Complex.re hsum
  have Him := congrArg Complex.im hsum

  norm_num [Complex.add_re, Complex.mul_re,
    hRe] at Hre
  norm_num [Complex.add_im, Complex.mul_im,
    hIm] at Him

  have hx : r.re ∈ Icc (-1 : ℝ) 1 := by
    have H := Complex.abs_re_le_norm r
    rw [hr] at H
    exact abs_le.mp H

  refine ⟨r.re, hx, ?_⟩
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    linarith
  · simp only [Complex.ofReal_im]
    linarith

/-- Existence of the inside/outside root pair
at every point outside the closed straight slit. -/
theorem ordered_roots_of_off_slit
    {u : ℂ}
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      u ≠ (x : ℂ)) :
    ∃ r s : ℂ,
      r+s = 2*u ∧ r*s = 1 ∧
      ‖r‖ < 1 ∧ 1 < ‖s‖ := by
  let v : ℂ := (u^2-1) ^ (1/2 : ℂ)

  have hv : v^2 = u^2-1 := by
    dsimp [v]
    rw [← Complex.cpow_mul_nat _ _ 2,
      show (1/2 : ℂ)*((2 : ℕ) : ℂ)=1 by norm_num,
      Complex.cpow_one]

  let r := u-v
  let s := u+v

  have hsum : r+s = 2*u := by
    dsimp [r, s]
    ring

  have hrs : r*s = 1 := by
    calc
      _ = u^2-v^2 := by
        dsimp [r, s]
        ring
      _ = 1 := by rw [hv]; ring

  have hn : ‖r‖*‖s‖ = 1 := by
    rw [← norm_mul, hrs, norm_one]

  have hne : ‖r‖ ≠ 1 := by
    intro H
    obtain ⟨x, hx, hu⟩ :=
      unit_root_on_slit hsum hrs H
    exact hoff x hx hu

  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : 1 < ‖s‖ := by
      by_contra! H
      have hh := mul_le_mul_of_nonneg_left
        H (norm_nonneg r)
      rw [hn, mul_one] at hh
      linarith
    exact ⟨r, s, hsum, hrs, hlt, hs⟩
  · have hs : ‖s‖ < 1 := by
      by_contra! H
      have hh := mul_le_mul_of_nonneg_left
        H (norm_nonneg r)
      rw [hn, mul_one] at hh
      linarith
    exact ⟨s, r, by rw [add_comm]; exact hsum,
      by rw [mul_comm]; exact hrs, hs, hgt⟩

theorem ordered_roots_unique
    {u r s r' s' : ℂ}
    (h₁ : r+s = 2*u) (hp₁ : r*s = 1)
    (h₂ : r'+s' = 2*u) (hp₂ : r'*s' = 1)
    (hs : 1 < ‖s‖) (hr' : ‖r'‖ < 1) :
    r = r' ∧ s = s' := by
  have H : (r'-r)*(r'-s) = 0 := by
    calc
      _ = r'^2-(r+s)*r'+r*s := by ring
      _ = r'^2-(r'+s')*r'+r'*s' := by
        rw [h₁, h₂, hp₁, hp₂]
      _ = 0 := by ring
  rcases mul_eq_zero.mp H with H | H
  · have he : r' = r := sub_eq_zero.mp H
    subst r'
    exact ⟨rfl, add_left_cancel (h₁.trans h₂.symm)⟩
  · rw [sub_eq_zero.mp H] at hr'
    linarith

/-- Vertical identity without an externally
supplied pair of roots. -/
theorem vertical_cauchy_off_slit
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      w ≠ verticalPoint a b x) :
    ∃ T : ℂ,
      T^2 = (w-(a : ℂ))^2+(b : ℂ)^2 ∧
      ‖w-(a : ℂ)-T‖ < b ∧
      IntervalIntegrable (verticalKernel a b w)
        volume (-1) 1 ∧
      (∫ x in (-1 : ℝ)..1,
        verticalKernel a b w x) /
        (2*(Real.pi : ℂ)*Complex.I) =
        (2*T)⁻¹ := by

  let c := verticalScale b
  have hc : c ≠ 0 :=
    mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hb.ne')
      Complex.I_ne_zero

  let u := (w-(a : ℂ))/c

  have hwu : (a : ℂ)+c*u = w := by
    dsimp [u]
    field_simp [hc] <;> ring

  have hu : ∀ x ∈ Icc (-1 : ℝ) 1,
      u ≠ (x : ℂ) := by
    intro x hx H
    apply hoff x hx
    calc
      w = (a : ℂ)+c*u := hwu.symm
      _ = verticalPoint a b x := by rw [H]; rfl

  obtain ⟨r, s, hsum, hrs, hr, hs⟩ :=
    ordered_roots_of_off_slit hu

  have hmid : (r+s)/2 = u := by
    rw [hsum]
    ring

  have hw' : (a : ℂ)+c*((r+s)/2) = w := by
    rw [hmid]
    exact hwu

  have hd : w-(a : ℂ) = c*((r+s)/2) := by
    rw [← hw']
    ring

  let T := c*((s-r)/2)

  have H := vertical_cauchy_identity
    (a := a) hb hr hs hrs
  dsimp only at H
  rw [hw'] at H

  refine ⟨T, ?_, ?_, H.1, H.2⟩

  · have hc2 : c^2 = -(b : ℂ)^2 := by
      dsimp [c, verticalScale]
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hd]
    calc
      T^2 = (c*((r+s)/2))^2-c^2*(r*s) := by
        dsimp [T]
        ring
      _ = _ := by rw [hrs, hc2]; ring

  · have hcn : ‖c‖ = b := by
      dsimp [c, verticalScale]
      rw [norm_mul, Complex.norm_of_nonneg hb.le,
        Complex.norm_I, mul_one]
    rw [hd, show c*((r+s)/2)-T=c*r by
      dsimp [T]; ring, norm_mul, hcn]
    simpa using mul_lt_mul_of_pos_left hr hb

/-! Block 2: endpoint connectors. -/

/-- Pointwise lower bound for the full
denominator on a circle around A. -/
theorem connector_denominator_lower
    {A B w z τ : ℂ} {b D δ : ℝ}
    (hb : 0 < b) (hD : 0 < D)
    (hδ : 0 < δ)
    (hδb : δ ≤ b) (hδD : δ ≤ D)
    (hAB : 2*b ≤ ‖A-B‖)
    (hAw : 2*D ≤ ‖A-w‖)
    (hz : ‖z-A‖ = δ)
    (hτ : τ^2 = (z-A)*(z-B)) :
    Real.sqrt (b*δ)*D ≤ ‖τ*(z-w)‖ := by

  have hB : b ≤ ‖z-B‖ := by
    have H := norm_add_le (A-z) (z-B)
    rw [show A-z+(z-B)=A-B by ring,
      norm_sub_rev A z, hz] at H
    linarith

  have hw : D ≤ ‖z-w‖ := by
    have H := norm_add_le (A-z) (z-w)
    rw [show A-z+(z-w)=A-w by ring,
      norm_sub_rev A z, hz] at H
    linarith

  have hsq : ‖τ‖^2 = δ*‖z-B‖ := by
    have H := congrArg (fun x : ℂ => ‖x‖) hτ
    simpa only [norm_pow, norm_mul, hz] using H

  have hs : b*δ ≤ ‖τ‖^2 := calc
    _ = δ*b := mul_comm _ _
    _ ≤ δ*‖z-B‖ :=
      mul_le_mul_of_nonneg_left hB hδ.le
    _ = _ := hsq.symm

  have hroot : Real.sqrt (b*δ) ≤ ‖τ‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg τ)]
      using Real.sqrt_le_sqrt hs

  rw [norm_mul]
  exact mul_le_mul hroot hw hD.le
    (norm_nonneg _)

/-- Integrability and the O(sqrt δ) estimate
on one circular endpoint connector.
τ is the continuous root along the arc. -/
theorem endpoint_connector_bound
    {A B w : ℂ} {b D δ α β : ℝ}
    {τ : ℝ → ℂ}
    (hb : 0 < b) (hD : 0 < D)
    (hδ : 0 < δ)
    (hδb : δ ≤ b) (hδD : δ ≤ D)
    (hAB : 2*b ≤ ‖A-B‖)
    (hAw : 2*D ≤ ‖A-w‖)
    (hab : α ≤ β)
    (hcont : ContinuousOn τ (Icc α β))
    (hsq : ∀ t ∈ Icc α β,
      τ t ^ 2 =
        (circleMap A δ t-A)*
        (circleMap A δ t-B)) :
    let F := fun t =>
      deriv (circleMap A δ) t /
        (τ t*(circleMap A δ t-w))
    IntervalIntegrable F volume α β ∧
    ‖∫ t in α..β, F t‖ ≤
      (Real.sqrt δ/(Real.sqrt b*D))*(β-α) := by

  intro F

  have hC : 0 < Real.sqrt (b*δ)*D :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hb hδ))
      hD

  have hden : ∀ t ∈ Icc α β,
      Real.sqrt (b*δ)*D ≤
        ‖τ t*(circleMap A δ t-w)‖ := by
    intro t ht
    apply connector_denominator_lower
      hb hD hδ hδb hδD hAB hAw
    · rw [circleMap_sub_center,
        norm_circleMap_zero, abs_of_nonneg hδ.le]
    · exact hsq t ht

  have hden0 : ∀ t ∈ Icc α β,
      τ t*(circleMap A δ t-w) ≠ 0 := by
    intro t ht e
    have H := hden t ht
    rw [e, norm_zero] at H
    linarith

  have hc : ContinuousOn F (Icc α β) := by
    have hnum : Continuous
        (fun t => circleMap 0 δ t * Complex.I) :=
      (continuous_circleMap 0 δ).mul
        continuous_const
    have hdc : ContinuousOn
        (fun t => τ t*(circleMap A δ t-w))
        (Icc α β) :=
      hcont.mul
        ((continuous_circleMap A δ).continuousOn.sub
          continuousOn_const)
    dsimp [F]
    simp_rw [deriv_circleMap]
    exact hnum.continuousOn.div₀ hdc hden0

  have hnorm : ∀ t ∈ Icc α β,
      ‖F t‖ ≤ δ/(Real.sqrt (b*δ)*D) := by
    intro t ht
    change ‖deriv (circleMap A δ) t /
      (τ t*(circleMap A δ t-w))‖ ≤ _
    rw [norm_div, deriv_circleMap, norm_mul,
      norm_circleMap_zero, abs_of_nonneg hδ.le,
      Complex.norm_I, mul_one]
    exact div_le_div_of_nonneg_left
      hδ.le hC (hden t ht)

  have HI :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := α) (b := β) (f := F)
      (C := δ/(Real.sqrt (b*δ)*D))
      (fun t ht => by
        rw [uIoc_of_le hab] at ht
        exact hnorm t ⟨ht.1.le, ht.2⟩)

  have heq :
      δ/(Real.sqrt (b*δ)*D) =
        Real.sqrt δ/(Real.sqrt b*D) := by
    calc
      _ = (Real.sqrt δ*Real.sqrt δ) /
          ((Real.sqrt b*Real.sqrt δ)*D) := by
        rw [Real.mul_self_sqrt hδ.le,
          Real.sqrt_mul hb.le]
      _ = _ := by
        field_simp [
          (Real.sqrt_pos.mpr hb).ne',
          (Real.sqrt_pos.mpr hδ).ne',
          hD.ne'] <;> ring

  rw [heq, abs_of_nonneg (sub_nonneg.mpr hab)] at HI
  exact ⟨hc.intervalIntegrable_of_Icc hab, HI⟩

#print axioms ordered_roots_of_off_slit
#print axioms ordered_roots_unique
#print axioms vertical_cauchy_off_slit
#print axioms connector_denominator_lower
#print axioms endpoint_connector_bound

end

end Nuttall.DeficitI.SlitDeformation
