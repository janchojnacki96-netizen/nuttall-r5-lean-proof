import Nuttall.DeficitIIVerticalScalarBudget
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- Exact real part of the actual phase multiplier.
    Both vertical rays and both signs of a are allowed. -/
theorem phaseM_re_vertical_exact
    {a y u h R ε : ℝ} {w : ℂ}
    (hu : 0 < u)
    (hy : 0 < y)
    (ha : a = u-h)
    (hwre : w.re = a)
    (hwim : |w.im| = y) :
    (phaseM u h R ε w).re =
      (2/R)*(a/(a^2+y^2)) +
        ε*(∫ s in (0 : ℝ)..1,
          verticalKernel u h y s) := by

  let D := phaseDenom u h w

  have him2 : w.im^2 = y^2 := by
    calc
      w.im^2 = |w.im|^2 := (sq_abs _).symm
      _ = y^2 := by rw [hwim]

  have hDr (s : ℝ) :
      (D s).re = u-h*s^2 := by
    simp only [D, phaseDenom,
      Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, hwre, ha]
    ring

  have hDi (s : ℝ) :
      (D s).im = s*w.im := by
    simp [D, phaseDenom, Complex.mul_im]

  have hDN (s : ℝ) :
      Complex.normSq (D s) =
        verticalDenSq u h y s := by
    rw [Complex.normSq_apply, hDr, hDi]
    unfold verticalDenSq
    calc
      _ = (u-h*s^2)^2+s^2*w.im^2 := by ring
      _ = _ := by rw [him2] <;> ring

  have hD₀ (s : ℝ) (hs : s ∈ Icc 0 1) :
      D s ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [hDN]
    exact verticalDenSq_pos hu hy

  have hF (s : ℝ) :
      ((D s)⁻¹).re =
        verticalKernel u h y s := by
    rw [Complex.inv_re, hDr, hDN]
    rfl

  have hcont : ContinuousOn D (Icc 0 1) := by
    unfold D phaseDenom
    fun_prop

  have hi :
      IntervalIntegrable
        (fun s => (D s)⁻¹) volume 0 1 :=
    (hcont.inv₀ hD₀).intervalIntegrable_of_Icc
      (by norm_num)

  let J : ℂ := ∫ s in (0 : ℝ)..1, (D s)⁻¹

  have hJre :
      J.re =
        ∫ s in (0 : ℝ)..1,
          verticalKernel u h y s := by
    simpa only [J, Complex.reCLM_apply, hF]
      using
        (Complex.reCLM.intervalIntegral_comp_comm
          hi).symm

  have hWnorm :
      Complex.normSq w = a^2+y^2 := by
    rw [Complex.normSq_apply, hwre]
    calc
      _ = a^2+w.im^2 := by ring
      _ = _ := by rw [him2]

  change
    (((2/R : ℝ) : ℂ)*w⁻¹+(ε : ℂ)*J).re = _

  simp only [Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

  rw [Complex.inv_re, hwre, hWnorm, hJre]

/-- Transfer the B4 scalar budget to the literal
    complex phase multiplier. -/
theorem phaseM_re_vertical_lower_signed
    {a y u h R ε : ℝ} {w : ℂ}
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (he : 0 ≤ ε)
    (hemax : ε ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*ε^3)
    (hy : 1 ≤ y)
    (hwre : w.re = a)
    (hwim : |w.im| = y) :
    ε/(64*(1+y)) ≤
      (phaseM u h R ε w).re := by

  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := by linarith
  have hR0 : 0 < R := by linarith

  have hI :=
    verticalKernel_integral_lower
      hu hu' hh hh' hy ha

  have hy2 : 0 < y^2 := by positivity

  have hden : 0 < a^2+y^2 :=
    add_pos_of_nonneg_of_pos
      (sq_nonneg a) hy2

  have hInv :
      -(|a|/y^2) ≤ a/(a^2+y^2) := by

    apply (le_div_iff₀ hden).2

    calc
      -(|a|/y^2)*(a^2+y^2)
          ≤ -(|a|/y^2)*y^2 :=
        mul_le_mul_of_nonpos_left
          (by linarith only [sq_nonneg a])
          (neg_nonpos.mpr (by positivity))
      _ = -|a| := by
        field_simp [hy0.ne'] <;> ring
      _ ≤ a := neg_abs_le a

  have hcoef : 2/R ≤ (2 : ℝ) := by
    exact (div_le_iff₀ hR0).2 (by linarith)

  have hRat :
      -(2*(|a|/y^2)) ≤
        (2/R)*(a/(a^2+y^2)) := by
    calc
      _ = 2*(-(|a|/y^2)) := by ring
      _ ≤ (2/R)*(-(|a|/y^2)) :=
        mul_le_mul_of_nonpos_right hcoef
          (neg_nonpos.mpr (by positivity))
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hInv
          (by positivity)

  have hErr :=
    mul_le_mul_of_nonneg_left hI he

  have hBudget :
      ε/(32*(1+y)) -
        (2+ε)*(|a|/y^2) ≤
          (phaseM u h R ε w).re := by

    rw [phaseM_re_vertical_exact
      hu0 hy0 ha hwre hwim]

    calc
      _ =
        -(2*(|a|/y^2)) +
          ε*(1/(32*(1+y))-|a|/y^2) := by ring
      _ ≤ _ := add_le_add hRat hErr

  exact vertical_phase_budget_absorb
    he hemax hy hab hBudget

/-- The uniform square-root bound for the
    finite parameter box 1 <= b <= 3.

    Part I has a more general private lemma;
    this is its small public specialization. -/
theorem exteriorRay_sqrt_lower_II
    {b t : ℝ}
    (hb : 1 ≤ b)
    (hB : b ≤ 3)
    (ht : 0 ≤ t) :
    min (Real.sqrt t) 1 / 5 ≤
      Real.sqrt (t*(2*b+t))/(1+b+t) := by

  have hden : 0 < 1+b+t := by linarith

  by_cases ht1 : t ≤ 1

  · have hs : Real.sqrt t ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ht1

    have hS :
        Real.sqrt t ≤
          Real.sqrt (t*(2*b+t)) := by
      apply Real.sqrt_le_sqrt
      have H :=
        mul_nonneg ht
          (show 0 ≤ 2*b+t-1 by linarith)
      nlinarith only [H]

    have hprod :
        Real.sqrt t*(1+b+t) ≤
          Real.sqrt t*5 :=
      mul_le_mul_of_nonneg_left
        (by linarith)
        (Real.sqrt_nonneg _)

    rw [min_eq_left hs]
    apply (le_div_iff₀ hden).2
    nlinarith only [hprod, hS]

  · have ht1' : 1 ≤ t := le_of_not_ge ht1

    have hs : 1 ≤ Real.sqrt t := by
      simpa using Real.sqrt_le_sqrt ht1'

    have hb0 : 0 ≤ b := by linarith

    have hS :
        t ≤ Real.sqrt (t*(2*b+t)) :=
      Real.le_sqrt_of_sq_le
        (by nlinarith only
          [mul_nonneg hb0 ht])

    rw [min_eq_right hs]
    apply (le_div_iff₀ hden).2
    linarith only [hS, hB, ht1']

/-- Tempo (5), on both actual signed exterior rays.

    The root and local phase are the existing
    physical definitions from Part I.

    No positivity of a or determinant assumption. -/
theorem exteriorPhysicalPhase_decay_signed
    {a b u h R lam ε σ t : ℝ}
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hB : b ≤ 3)
    (he : 0 ≤ ε)
    (hemax : ε ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*ε^3)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+ε))
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t) :
    (exteriorPhysicalPhase a b u h R lam ε σ
      (exteriorPhaseRayPoint a b σ t)).re ≤
        -(ε/480)*min (t^(3/2 : ℝ)) t := by

  have hu0 : 0 < u := by linarith
  have hb0 : 0 < b := by linarith
  have hR0 : 0 < R := by linarith

  let W := exteriorPhaseRayPoint a b σ
  let Φ := exteriorPhysicalPhase a b u h R lam ε σ

  let F (x : ℝ) := (Φ (W x)).re

  let F₁ (x : ℝ) :=
    -(Real.sqrt (x*(2*b+x)))*
      (phaseM u h R ε (W x)).re

  have hFc : ContinuousOn F (Ici 0) := by
    intro x hx

    have hc : ContinuousAt W x := by
      unfold W exteriorPhaseRayPoint
      fun_prop

    have H :=
      exteriorPhysicalPhase_continuousAt_ray
        (a := a) (h := h) (R := R)
        (lam := lam) (ε := ε)
        hu0 hb0 hx hσ

    exact
      (Complex.continuous_re.continuousAt.comp
        (H.comp (f := W) hc)).continuousWithinAt

  have hF₀ : F 0 = 0 := by
    unfold F Φ W
    rw [exteriorPhysicalPhase_tip_zero hb0 hσ,
      Complex.zero_re]

  have hD (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (F₁ x) x :=
    exteriorPhysicalPhase_real_ray_deriv
      hu0 hb0 hx hσ hR0 ha hb₂ hs hl

  have hder (x : ℝ) (hx : 0 < x) :
      F₁ x ≤
        -(ε/320)*min (Real.sqrt x) 1 := by

    have hWre : (W x).re = a := by
      simp [W, exteriorPhaseRayPoint,
        Complex.mul_re]

    have hWim₀ : (W x).im = σ*(b+x) := by
      simp [W, exteriorPhaseRayPoint,
        Complex.mul_im]

    have hWim : |(W x).im| = b+x := by
      rw [hWim₀, abs_mul,
        abs_of_pos (add_pos hb0 hx)]
      rcases hσ with hσ' | hσ' <;>
        simp [hσ']

    have hy : 1 ≤ b+x := by linarith

    have hM :=
      phaseM_re_vertical_lower_signed
        hu hu' hh hh' hR he hemax
        ha hab hy hWre hWim

    have hscale :
        ε/(64*(1+(b+x))) =
          (ε/64)/(1+b+x) := by
      rw [div_div]
      congr 2 <;> ring

    rw [hscale] at hM

    have hS :=
      exteriorRay_sqrt_lower_II hb hB hx.le

    let S := Real.sqrt (x*(2*b+x))

    have hS0 : 0 ≤ S := Real.sqrt_nonneg _

    calc
      F₁ x ≤ -S*((ε/64)/(1+b+x)) :=
        mul_le_mul_of_nonpos_left hM
          (neg_nonpos.mpr hS0)
      _ = -(ε/64)*(S/(1+b+x)) := by ring
      _ ≤ -(ε/64)*(min (Real.sqrt x) 1/5) :=
        mul_le_mul_of_nonpos_left hS
          (by linarith only [he])
      _ = _ := by ring

  have H :=
    exteriorRay_integrate_rate
      (f := F) (f' := F₁)
      (k := ε/320)
      (by positivity)
      hF₀ hFc hD hder t ht

  change F t ≤ _
  exact H.trans_eq (by ring)

end
end Nuttall.DeficitII
