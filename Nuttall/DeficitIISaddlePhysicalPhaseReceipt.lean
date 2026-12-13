import Nuttall.DeficitIISaddleLiteralPhaseMatch

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot

noncomputable section

def c18LocalT (a b : ℝ) (w : ℂ) : ℂ :=
  -I*(w-cartPoint a b)

def c18ActualLift
    (a b : ℝ) (χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  c18Factor b (c18LocalT a b w)*
    curvedGamma a b χ w ^ 2

/-- Exact root selection on the upper actual
correction vertical, including height b. -/
theorem c18_actual_lift_receipt
    (a b : ℝ) (χ : ℝ → ℝ) (w : ℂ)
    (hb : 0 < b)
    (hx : a < w.re)
    (hy : b ≤ w.im)
    (hsector :
      |(c18Factor b
        (c18LocalT a b w)).im| <
        (c18Factor b
          (c18LocalT a b w)).re) :

    let t := c18LocalT a b w
    let z := c18ActualLift a b χ w

    z^2 = t ∧
    0 < z.re ∧
    z.im < 0 ∧
    |z.im| ≤ z.re ∧
    c18W a b z = w ∧
    c18T b z = curvedRoot a b χ w := by

  intro t z

  let F := c18Factor b t
  let Q := curvedGamma a b χ w ^ 2

  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.re H
    rw [cartPoint_re] at H'
    linarith only [hx,H']

  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.re H
    rw [cartPoint_re] at H'
    linarith only [hx,H']

  have hJ : w ∉ oldSlit a b :=
    fun H => (ne_of_gt hx) H.1

  have hU : w ∉ betweenCuts a b χ :=
    fun H => (not_lt_of_ge hy) H.1.2

  have hRatio :
      0 < (cutRatio a b w).re := by

    unfold cutRatio

    rw [Complex.div_re]

    simp only [
      Complex.sub_re,Complex.sub_im,
      cartPoint_re,cartPoint_im]

    rw [← add_div]
    apply div_pos _
      (Complex.normSq_pos.mpr
        (sub_ne_zero.mpr hB))

    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx))
      (mul_nonneg (sub_nonneg.mpr hy)
        (by linarith))

  have hr0 : cutRatio a b w ≠ 0 := by
    intro H
    simp [H] at hRatio

  have hQsq :
      Q^2 = cutRatio a b w := by

    change
      (curvedGamma a b χ w ^ 2)^2 =
        cutRatio a b w

    rw [← pow_mul]

    exact curvedGamma_fourth hA hB

  have hQeq :
      Q = c12Half (cutRatio a b w) := by

    dsimp [Q]

    rw [gamma_outside_cuts hb hJ hU]

    unfold principalQuarter c12Half

    rw [Complex.cpow_def_of_ne_zero hr0,
      ← Complex.exp_nat_mul]

    congr 1

    push_cast <;> ring

  have hQre : 0 < Q.re := by
    rw [hQeq]
    exact c12_half_re_pos _ hRatio

  have hQim : |Q.im| ≤ Q.re := by

    have H :=
      congrArg Complex.re hQsq

    simp [pow_two,Complex.mul_re] at H

    apply
      (sq_le_sq₀ (abs_nonneg Q.im)
        hQre.le).mp

    rw [sq_abs]

    nlinarith only [H,hRatio]

  have hwa :
      w-cartPoint a b = I*t := by
    dsimp [t,c18LocalT]
    calc
      _ = -(I^2)*(w-cartPoint a b) := by
        rw [Complex.I_sq]
        ring
      _ = _ := by ring

  have hwb :
      w-cartPoint a (-b) =
        I*(((2*b : ℝ) : ℂ)+t) := by

    rw [mul_add,← hwa]

    unfold cartPoint

    push_cast <;> ring

  have hc : ((2*b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) hb.ne')

  have hct :
      ((2*b : ℝ) : ℂ)+t ≠ 0 := by

    intro H

    rw [H,mul_zero] at hwb

    exact hB (sub_eq_zero.mp hwb)

  have harg :
      1+t/((2*b : ℝ) : ℂ) ≠ 0 := by

    intro H

    apply hct

    calc
      _ = ((2*b : ℝ) : ℂ)*
          (1+t/((2*b : ℝ) : ℂ)) := by
        field_simp [hc] <;> ring
      _ = 0 := by rw [H,mul_zero]

  have hFsq :
      F^2 = ((2*b : ℝ) : ℂ)+t := by

    unfold F c18Factor

    apply rootFactor_square hc _ harg

    exact_mod_cast
      Real.sq_sqrt
        (show 0 ≤ 2*b by positivity)

  have hQratio :
      Q^2 = t/(((2*b : ℝ) : ℂ)+t) := by

    rw [hQsq,cutRatio,hwa,hwb]

    field_simp [Complex.I_ne_zero,hct]
    <;> ring

  have hzF : z = F*Q := rfl

  have hzsq : z^2 = t := by

    rw [hzF,mul_pow,hFsq,hQratio]

    field_simp [hct] <;> ring

  have hzRe : 0 < z.re := by

    rw [hzF,Complex.mul_re]

    have h1 :
        F.im * Q.im ≤ |F.im| * |Q.im| := by
      rw [← abs_mul]
      exact le_abs_self _

    have h2 :=
      mul_le_mul_of_nonneg_left
        hQim (abs_nonneg F.im)

    have h3 :=
      mul_lt_mul_of_pos_right
        hsector hQre

    linarith only [h1,h2,h3]

  have htRe : t.re = w.im-b := by
    simp [t,c18LocalT,Complex.mul_re,
      Complex.mul_im]

  have htIm : t.im = a-w.re := by
    simp [t,c18LocalT,Complex.mul_re,
      Complex.mul_im]
    <;> ring

  have hzIm : z.im < 0 := by

    have H := congrArg Complex.im hzsq

    simp [pow_two,Complex.mul_im,htIm] at H

    by_contra! h

    nlinarith only [
      H,hx,mul_nonneg hzRe.le h]

  have hzSector : |z.im| ≤ z.re := by

    have H := congrArg Complex.re hzsq

    simp [pow_two,Complex.mul_re,htRe] at H

    apply
      (sq_le_sq₀
        (abs_nonneg z.im) hzRe.le).mp

    rw [sq_abs]

    linarith only [H,hy]

  have hw :
      c18W a b z = w := by

    unfold c18W

    rw [hzsq,← hwa]

    ring

  have hRoot :
      c18T b z = curvedRoot a b χ w := by

    unfold c18T

    rw [hzsq,hzF]

    change I*(F*Q)*F = _

    calc
      _ = (I*F^2)*Q := by ring
      _ = (w-cartPoint a (-b))*Q := by
        rw [hFsq,← hwb]
      _ = _ := rfl

  exact ⟨hzsq,hzRe,hzIm,hzSector,hw,hRoot⟩

end
end Nuttall.DeficitII

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.VerticalRoot

noncomputable section

theorem c18_literal_point
    (a b u h R lam e r : ℝ)
    (α : ℂ) (χ : ℝ → ℝ) (w : ℂ)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (D : C18Disk a b u h R lam e r α)

    (hx : a < w.re)
    (hy : b ≤ w.im)
    (hsmall :
      ‖w-cartPoint a b‖ < r^2) :

    let z := c18ActualLift a b χ w
    let H := tempoSaddleH a b u h R e

    z ∈ ball (0 : ℂ) r ∧
    0 < z.re ∧
    z.im < 0 ∧
    |z.im| ≤ z.re ∧
    z^2 = c18LocalT a b w ∧

    c18LiteralPhi a b u h R lam e χ w =
      tempoSaddleLiftedPhase
        a b u h R lam e α z+
        c18Period lam ∧

    c18LiteralPhi a b u h R lam e χ w =
      I*z^3*radialJ H (z^2)+
        c18Period lam := by

  intro z H

  let t := c18LocalT a b w

  have htNorm :
      ‖t‖ = ‖w-cartPoint a b‖ := by
    simp [t,c18LocalT,norm_mul]

  have hr2 : r^2 ≤ r := by
    nlinarith only [
      mul_nonneg hr.le
        (sub_nonneg.mpr hr1)]

  have ht : t ∈ ball (0 : ℂ) r := by

    rw [mem_ball,dist_zero_right,htNorm]

    exact hsmall.trans_le hr2

  obtain ⟨hzsq,hzr,hzi,hzs,hw,hRoot⟩ :=
    c18_actual_lift_receipt
      a b χ w hb hx hy
      (D.factor_sector t ht)

  have hzMem : z ∈ ball (0 : ℂ) r := by

    rw [mem_ball,dist_zero_right]

    apply (sq_lt_sq₀ (norm_nonneg z) hr.le).mp

    rw [← norm_pow,hzsq]

    exact htNorm.trans_lt hsmall

  have hSheets := D.sheets z hzMem

  dsimp only at hSheets

  rw [hw,hRoot] at hSheets

  have hw0 : w ≠ 0 := by
    intro H₀
    rw [H₀,Complex.zero_im] at hy
    linarith only [hb,hy]

  have hA : w ≠ cartPoint a b := by
    intro H₀
    have H₁ := congrArg Complex.re H₀
    rw [cartPoint_re] at H₁
    linarith only [hx,H₁]

  have hB : w ≠ cartPoint a (-b) := by
    intro H₀
    have H₁ := congrArg Complex.re H₀
    rw [cartPoint_re] at H₁
    linarith only [hx,H₁]

  have hT :
      curvedRoot a b χ w ^ 2 =
        radicand a b w := by

    rw [curvedRoot_square hA hB]

    unfold radicand cartPoint

    push_cast

    linear_combination
      -((b : ℂ)^2)*Complex.I_sq

  have hSum :=
    c18_upper_G_sum
      (a := a) (b := b) (u := u) (h := h)
      (R := R) (lam := lam) (e := e)
      hu hh ha hb2 hw0 hT hsolve
      hSheets.1.1 hSheets.2.1
      hSheets.1.2 hSheets.2.2

  have hLevel :=
    upperVerticalGConstant_sub_calibratedMellinLevel
      (a := a) (R := R) (lam := lam) (ε := e)
      hu hh

  have hPhase :
      c18LiteralPhi a b u h R lam e χ w =
        phaseWithRoot a u h R lam e w
          (curvedRoot a b χ w)+
            c18Period lam := by

    unfold c18LiteralPhi c14Phase
      c18LiteralG phaseWithRoot c18Period

    linear_combination hSum+hLevel

  have hLift :
      tempoSaddleLiftedPhase
        a b u h R lam e α z =
          phaseWithRoot a u h R lam e w
            (curvedRoot a b χ w) := by

    rw [c18_lifted_phase_literal
      a b u h R lam e α z hb hα,
      hw,hRoot]

  have hValue :
      c18LiteralPhi a b u h R lam e χ w =
        tempoSaddleLiftedPhase
          a b u h R lam e α z+
            c18Period lam := by

    rw [hPhase,← hLift]

  exact ⟨hzMem,hzr,hzi,hzs,hzsq,hValue,
    hValue.trans
      (congrArg
        (fun v : ℂ => v+c18Period lam)
        (D.radial z hzMem))⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c18_joint_analytic
#print axioms Nuttall.DeficitII.c18_joint_common_radius
#print axioms Nuttall.DeficitII.c18_lifted_phase_literal
#print axioms Nuttall.DeficitII.c18_joint_phi_literal
#print axioms Nuttall.DeficitII.c18_common_physical_disk
#print axioms Nuttall.DeficitII.c18_upper_G_sum
#print axioms Nuttall.DeficitII.c18_period_exp
#print axioms Nuttall.DeficitII.c18_actual_lift_receipt
#print axioms Nuttall.DeficitII.c18_literal_point
