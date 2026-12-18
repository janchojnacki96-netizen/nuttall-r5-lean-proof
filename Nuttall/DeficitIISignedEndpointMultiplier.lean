import Nuttall.DeficitIIFiveRankGeometry
import Nuttall.DeficitIIVerticalLinearBudget
import Nuttall.DeficitIIVerticalPhaseDecay
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology Interval

noncomputable section

set_option autoImplicit false

/-- Translate the existing Part I analytic disk.
    The actual signed endpoint is retained. -/
theorem a19_signed_multiplier_disk
    {a b u h R e σ : ℝ}
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ e)
    (hb : 1 ≤ b)
    (ha : |a| ≤ 1/16)
    (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    AnalyticOnNhd ℂ
      (fun z => phaseM u h R e (A+z))
      (ball 0 (1/16)) ∧
    ∀ z ∈ ball (0:ℂ) (1/16),
      ‖phaseM u h R e (A+z)‖ ≤
        8*(2/R+e) := by

  intro A

  let A₀ := endpointPoint 0 b σ

  have hu0 : 0 < u := by linarith

  have hA :
      A = A₀+(a:ℂ) := by
    apply Complex.ext <;>
      simp [A,A₀,endpointPoint]

  have hIm : |A₀.im| = b := by
    rcases hσ with H | H <;>
      simp [A₀,endpointPoint,H,
        abs_of_nonneg (zero_le_one.trans hb)]

  obtain ⟨hAna,hBound⟩ :=
    endpointPhaseMultiplier_uniformDisk
      (A:=A₀) (d:=1/4)
      hu0 hh hR he
      (by norm_num)
      (by simp [A₀,endpointPoint])
      (by linarith)
      (by rw [hIm]; linarith)

  have hZ (z : ℂ)
      (hz : z ∈ ball (0:ℂ) (1/16)) :
      (a:ℂ)+z ∈
        ball (0:ℂ) ((1/4:ℝ)/2) := by

    have hz' : ‖z‖ < 1/16 := by
      simpa only [mem_ball,dist_zero_right]
        using hz

    rw [mem_ball,dist_zero_right]

    have H := norm_add_le (a:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs] at H

    linarith only [H,ha,hz']

  constructor

  · intro z hz

    have hT :
        AnalyticAt ℂ
          (fun v : ℂ => (a:ℂ)+v) z :=
      analyticAt_const.add analyticAt_id

    have H :=
      (hAna _ (hZ z hz)).comp hT

    simpa only [Function.comp_def,hA,add_assoc]
      using H

  · intro z hz

    calc
      _ = ‖phaseM u h R e
          (A₀+((a:ℂ)+z))‖ := by
        rw [hA,add_assoc]
      _ ≤ (2/R+e)/((1/4:ℝ)/2) :=
        hBound _ (hZ z hz)
      _ = _ := by ring

/-- Reuse B5's exact real-part identity and
    A17a's linear absorption budget. -/
theorem a19_phaseM_re_vertical_lower_linear
    {a y u h R e : ℝ} {w : ℂ}
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (ha : a = u-h)
    (hbudget : 384*|a| ≤ e)
    (hy : 1 ≤ y)
    (hwre : w.re = a)
    (hwim : |w.im| = y) :
    e/(64*(1+y)) ≤
      (phaseM u h R e w).re := by

  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := by linarith
  have hR0 : 0 < R := by linarith

  have hI :=
    verticalKernel_integral_lower
      hu hu' hh hh' hy ha

  have hden : 0 < a^2+y^2 := by positivity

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

  have hcoef : 2/R ≤ 2 :=
    (div_le_iff₀ hR0).2 (by linarith)

  have hRat :
      -(2*(|a|/y^2)) ≤
        (2/R)*(a/(a^2+y^2)) := by

    calc
      _ = 2*(-(|a|/y^2)) := by ring
      _ ≤ (2/R)*(-(|a|/y^2)) :=
        mul_le_mul_of_nonpos_right
          hcoef
          (neg_nonpos.mpr (by positivity))
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hInv
          (by positivity)

  have hErr :=
    mul_le_mul_of_nonneg_left hI he

  apply vertical_phase_budget_absorb_linear
    he he1 hy hbudget

  rw [phaseM_re_vertical_exact
    hu0 hy0 ha hwre hwim]

  calc
    _ = -(2*(|a|/y^2))+
        e*(1/(32*(1+y))-|a|/y^2) := by ring
    _ ≤ _ := add_le_add hRat hErr

/-- The signed imaginary component does not
    require a nonnegative real endpoint. -/
theorem a19_endpoint_im_lower
    {a b u h R e σ : ℝ}
    (hu : 0 < u)
    (hb : 0 < b)
    (he : 0 ≤ e)
    (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    (2/R)*(b/(a^2+b^2)) ≤
      -σ*(phaseM u h R e A).im := by

  intro A

  let D := phaseDenom u h A

  have hσne : σ ≠ 0 := by
    rcases hσ with H | H <;> simp [H]

  have hDim (s : ℝ) :
      (D s).im = s*(σ*b) := by
    simp [D,A,endpointPoint,
      phaseDenom,Complex.mul_im]

  have hD₀ (s : ℝ)
      (hs : s ∈ Icc (0:ℝ) 1) :
      D s ≠ 0 := by

    by_cases H : s = 0

    · subst s
      simp [D,phaseDenom,hu.ne']

    · intro E
      have J := congrArg Complex.im E
      rw [hDim,Complex.zero_im] at J
      exact
        (mul_ne_zero H
          (mul_ne_zero hσne hb.ne')) J

  have hc : ContinuousOn D (Icc 0 1) := by
    unfold D phaseDenom
    fun_prop

  have hi :
      IntervalIntegrable
        (fun s => (D s)⁻¹) volume 0 1 :=
    (hc.inv₀ hD₀).intervalIntegrable_of_Icc
      (by norm_num)

  let J : ℂ :=
    ∫ s in (0:ℝ)..1, (D s)⁻¹

  have hJim :
      J.im =
        ∫ s in (0:ℝ)..1, ((D s)⁻¹).im := by
    simpa only [J,Complex.imCLM_apply] using
      (Complex.imCLM.intervalIntegral_comp_comm
        hi).symm

  have hJi : 0 ≤ -σ*J.im := by

    rw [hJim,← intervalIntegral.integral_const_mul]

    apply intervalIntegral.integral_nonneg
      (by norm_num)

    intro s hs

    rw [Complex.inv_im,hDim,← mul_div_assoc]

    have H :
        -σ*(-(s*(σ*b))) = s*b := by
      rcases hσ with H | H <;>
        rw [H] <;> ring

    rw [H]

    exact div_nonneg
      (mul_nonneg hs.1 hb.le)
      (Complex.normSq_nonneg _)

  have hN :
      Complex.normSq A = a^2+b^2 := by

    rw [Complex.normSq_apply]

    change a*a+(σ*b)*(σ*b) = _

    rcases hσ with H | H <;>
      rw [H] <;> ring

  have hAi :
      -σ*A⁻¹.im = b/(a^2+b^2) := by

    rw [Complex.inv_im,hN,← mul_div_assoc]

    change
      (-σ*(-(σ*b)))/(a^2+b^2) = _

    have H : -σ*(-(σ*b)) = b := by
      rcases hσ with H | H <;>
        rw [H] <;> ring

    rw [H]

  change
    (2/R)*(b/(a^2+b^2)) ≤
      -σ*(((2/R:ℝ):ℂ)*A⁻¹+(e:ℂ)*J).im

  simp only [Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]

  rw [← hAi]

  nlinarith only [mul_nonneg he hJi]

/-- All input boxes follow from A16 itself
    and the linear budget. -/
theorem a19_saddle_box
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e) :
    |S.a| ≤ 1/16 ∧
    S.u ≤ 2 ∧ S.h ≤ 2 ∧
    1 ≤ S.b ∧ S.b ≤ 3 ∧
    S.a^2+S.b^2 = S.R^2 := by

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hsum : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hgeom :
      S.a^2+S.b^2 = S.R^2 := by
    rw [S.a_eq,S.b_eq,hsum]
    ring

  have ha : |S.a| ≤ 1/16 := by
    linarith only [hbudget,he1]

  have hab := abs_le.mp ha

  have hu : S.u ≤ 2 := by
    linarith only [
      hsum,S.a_eq,S.R_box.2,hab.2]

  have hh : S.h ≤ 2 := by
    linarith only [
      hsum,S.a_eq,S.R_box.2,hab.1]

  have ha₂ :=
    (sq_le_sq₀ (abs_nonneg S.a)
      (by norm_num : (0:ℝ) ≤ 1/16)).mpr ha

  rw [sq_abs] at ha₂

  have hR₂ :=
    (sq_le_sq₀
      (by norm_num : (0:ℝ) ≤ 3/2)
      hR.le).mpr S.R_box.1

  have hb₁ : 1 ≤ S.b := by

    apply (sq_le_sq₀
      (by norm_num : (0:ℝ) ≤ 1)
      S.b_pos.le).mp

    nlinarith only [hgeom,ha₂,hR₂]

  have hbR : S.b ≤ S.R := by

    apply (sq_le_sq₀ S.b_pos.le hR.le).mp

    linarith only [hgeom,sq_nonneg S.a]

  exact ⟨ha,hu,hh,hb₁,
    hbR.trans S.R_box.2,hgeom⟩

/-- Actual analytic input at both physical tips.
    The positive H(0) is derived, not assumed. -/
theorem a19_signed_endpoint_input
    {e lam σ : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint S.a S.b σ
    let B₀ := endpointFactor S.b σ
    let m := fun z : ℂ =>
      phaseM S.u S.h S.R e (A+z)
    let H := endpointH
      (2*(A-(S.a:ℂ))) B₀ m

    AnalyticOnNhd ℂ m (ball 0 (1/16)) ∧
    (∀ z ∈ ball (0:ℂ) (1/16),
      ‖m z‖ ≤ 8*(2/S.R+e)) ∧
    e/(64*(1+S.b)) ≤ (m 0).re ∧
    2/27 ≤ -σ*(m 0).im ∧
    2/27 ≤ (H 0).re := by

  intro A B₀ m H

  obtain ⟨ha,hu,hh,hb₁,hb₃,hgeom⟩ :=
    a19_saddle_box S he1 hbudget

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hu0 : 0 < S.u := by
    linarith [S.u_lower]

  obtain ⟨hm,hmb⟩ :=
    a19_signed_multiplier_disk
      S.u_lower S.h_pos.le hR he
      hb₁ ha hσ

  have hAim : |A.im| = S.b := by
    rcases hσ with E | E <;>
      simp [A,endpointPoint,E,
        abs_of_pos S.b_pos]

  have hRe :
      e/(64*(1+S.b)) ≤ (m 0).re := by

    have J :=
      a19_phaseM_re_vertical_lower_linear
        (R := S.R) (y := S.b) (w := A)
        S.u_lower hu S.h_pos.le hh
        (by linarith [S.R_box.1])
        he he1 S.a_eq hbudget
        hb₁ rfl hAim

    simpa only [m,add_zero] using J

  have hIm :
      2/27 ≤ -σ*(m 0).im := by

    have J :=
      a19_endpoint_im_lower
        (a:=S.a) (R:=S.R) (e:=e)
        (h:=S.h) hu0 S.b_pos he hσ

    rw [hgeom] at J

    have hR₃ : S.R^3 ≤ (3:ℝ)^3 :=
      pow_le_pow_left₀
        hR.le S.R_box.2 3

    calc
      (2/27:ℝ) ≤ 2*S.b/S.R^3 := by
        apply (le_div_iff₀
          (pow_pos hR 3)).2
        linarith only [hR₃,hb₁]
      _ = (2/S.R)*(S.b/S.R^2) := by
        field_simp [hR.ne'] <;> ring
      _ ≤ _ := by
        simpa only [m,add_zero] using J

  have hRe₀ : 0 ≤ (m 0).re :=
    (by positivity :
      0 ≤ e/(64*(1+S.b))).trans hRe

  have hTilt :
      2/27 ≤ (m 0).re-σ*(m 0).im := by
    linarith only [hRe₀,hIm]

  have hSqrt : (1:ℝ) ≤ Real.sqrt S.b := by
    simpa using Real.sqrt_le_sqrt hb₁

  have hH :
      (H 0).re =
        Real.sqrt S.b *
          ((m 0).re-σ*(m 0).im) := by

    simp only [H,endpointH,rootFactor_zero,
      Complex.mul_re]

    change
      Real.sqrt S.b*(m 0).re -
        (σ*Real.sqrt S.b)*(m 0).im = _

    ring

  refine ⟨hm,hmb,hRe,hIm,?_⟩

  rw [hH]

  calc
    (2/27:ℝ) = 1*(2/27) := by ring
    _ ≤ _ := mul_le_mul hSqrt hTilt
      (by norm_num)
      (Real.sqrt_nonneg _)

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a19_signed_multiplier_disk
#print axioms Nuttall.DeficitII.a19_phaseM_re_vertical_lower_linear
#print axioms Nuttall.DeficitII.a19_endpoint_im_lower
#print axioms Nuttall.DeficitII.a19_saddle_box
#print axioms Nuttall.DeficitII.a19_signed_endpoint_input
