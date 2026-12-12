import Nuttall.DeficitICurvedCauchyDeformation
import Nuttall.DeficitISlitDeformation

namespace Nuttall.DeficitI.CurvedCauchyValue

open Complex Set MeasureTheory
open Nuttall.DeficitI.VerticalSlit
open Nuttall.DeficitI.SlitDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open scoped Interval Topology

noncomputable section

/-! Exact affine transport of the vertical integral. -/

theorem verticalPoint_cart
    (a b x : ℝ) :
    verticalPoint a b x =
      cartPoint a (b*x) := by
  unfold verticalPoint verticalScale cartPoint
  push_cast
  ring

theorem stripRoot_vertical_scaled
    {a b x : ℝ}
    (hb : 0 < b)
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    stripRoot a b (cartPoint a (b*x)) =
      ((b*Real.sqrt (1-x^2):ℝ):ℂ) := by

  have hy : b*x ∈ Ioo (-b) b := by
    constructor
    · simpa using
        mul_lt_mul_of_pos_left hx.1 hb
    · simpa using
        mul_lt_mul_of_pos_left hx.2 hb

  have hs : 0 < 1-x^2 := by
    nlinarith [
      mul_pos (sub_pos.mpr hx.2)
        (show 0 < 1+x by linarith [hx.1])]

  let z := cartPoint a (b*x)
  let T := stripRoot a b z
  let U : ℂ :=
    ((b*Real.sqrt (1-x^2):ℝ):ℂ)

  obtain ⟨hTsq,hTpos⟩ :=
    stripRoot_data (a := a)
      (z := z) (by simpa [z] using hy)

  have hUpos : 0 < U.re := by
    change 0 < b*Real.sqrt (1-x^2)
    exact mul_pos hb (Real.sqrt_pos.mpr hs)

  have hUsq :
      U^2 = ((b^2*(1-x^2):ℝ):ℂ) := by
    dsimp [U]
    rw [← Complex.ofReal_pow,
      mul_pow,Real.sq_sqrt hs.le]

  have hrad :
      radicand a b z =
        ((b^2*(1-x^2):ℝ):ℂ) := by
    calc
      _ = ((b:ℂ)*(x:ℂ))^2 *
          Complex.I^2+(b:ℂ)^2 := by
        unfold z radicand cartPoint
        push_cast
        ring
      _ = _ := by
        rw [Complex.I_sq]
        push_cast
        ring

  have he :
      (T-U)*(T+U) = 0 := by
    change T^2 = radicand a b z at hTsq
    linear_combination hTsq-hUsq+hrad

  rcases mul_eq_zero.mp he with H | H

  · exact sub_eq_zero.mp H

  · have H' := congrArg Complex.re H
    rw [Complex.add_re,Complex.zero_re] at H'
    change 0 < T.re at hTpos
    linarith

theorem verticalKernel_eq_scaled
    {a b x : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    verticalKernel a b w x =
      (b:ℂ)*verticalPlusDensity a b w (b*x) := by

  have hV :
      verticalPlus b x =
        -stripRoot a b (cartPoint a (b*x)) := by
    rw [stripRoot_vertical_scaled hb hx]
    unfold verticalPlus
    push_cast
    ring

  rw [verticalKernel,
    (verticalPoint_hasDerivAt a b x).deriv,
    hV,verticalPoint_cart,
    verticalPlusDensity]

  unfold verticalScale
  rw [div_eq_mul_inv]
  ring

theorem vertical_integral_scaling
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b) :
    (∫ x in (-1:ℝ)..1,
      verticalKernel a b w x) =
    ∫ y in (-b)..b,
      verticalPlusDensity a b w y := by

  calc
    _ = ∫ x in (-1:ℝ)..1,
        (b:ℂ)*
          verticalPlusDensity a b w (b*x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le
        (by norm_num)
      intro x hx
      exact verticalKernel_eq_scaled hb hx

    _ = (b:ℂ)*
        (∫ x in (-1:ℝ)..1,
          verticalPlusDensity a b w (b*x)) :=
      intervalIntegral.integral_const_mul _ _

    _ = _ := by
      simpa only [
        Complex.real_smul,mul_neg,mul_one]
      using
        (intervalIntegral.smul_integral_comp_mul_left
          (a := (-1:ℝ)) (b := 1)
          (verticalPlusDensity a b w) b)

/-! Identification of the normalized root
on the entire right half-plane. -/

/-- Positivity of the actual principal trace.
The logarithm difference is justified by
the argument bounds of both factors. -/
theorem principalTrace_re_pos_right
    {a b : ℝ} {w : ℂ}
    (hx : a < w.re) :
    0 < (principalTrace a b w).re := by

  let X := w-cartPoint a b
  let Y := w-cartPoint a (-b)

  have hXr : 0 < X.re := by
    simpa [X,Complex.sub_re] using
      sub_pos.mpr hx

  have hYr : 0 < Y.re := by
    simpa [Y,Complex.sub_re] using
      sub_pos.mpr hx

  have hX0 : X ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hXr
    exact (lt_irrefl _ hXr)

  have hY0 : Y ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hYr
    exact (lt_irrefl _ hYr)

  have hXa :=
    abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hXr))

  have hYa :=
    abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hYr))

  have hlog :
      Complex.log (X/Y) =
        Complex.log X-Complex.log Y := by

    have hlo :
        -Real.pi <
          (Complex.log X-Complex.log Y).im := by
      rw [Complex.sub_im,
        Complex.log_im,Complex.log_im]
      linarith [hXa.1,hYa.2]

    have hhi :
        (Complex.log X-Complex.log Y).im
          ≤ Real.pi := by
      rw [Complex.sub_im,
        Complex.log_im,Complex.log_im]
      linarith [hXa.2,hYa.1]

    have H := Complex.log_exp hlo hhi

    rw [Complex.exp_sub,
      Complex.exp_log hX0,
      Complex.exp_log hY0] at H

    exact H

  have hP :
      principalTrace a b w =
        Complex.exp
          ((Complex.log X+Complex.log Y)/2) := by

    calc
      _ = Y*Complex.exp
          ((Complex.log X-Complex.log Y)/2) := by

        change Y*
          Complex.exp (Complex.log (X/Y)/4)^2 = _

        rw [← Complex.exp_nat_mul _ 2,hlog,
          show ((2:ℕ):ℂ)*
              ((Complex.log X-Complex.log Y)/4) =
            (Complex.log X-Complex.log Y)/2
            by ring]

      _ = Complex.exp (Complex.log Y) *
          Complex.exp
            ((Complex.log X-Complex.log Y)/2) := by
        rw [Complex.exp_log hY0]

      _ = _ := by
        rw [← Complex.exp_add]
        congr 1
        ring

  have him :
      ((Complex.log X+Complex.log Y)/2).im =
        (X.arg+Y.arg)/2 := by

    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_im,
      Complex.add_im,
      Complex.log_im,Complex.log_im]

  rw [hP,Complex.exp_re,him]

  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hXa.1,hYa.1],
       by linarith [hXa.2,hYa.2]⟩)

/-- The right-hand curved branch satisfies
the original normalized vertical-root
specification, not just its square equation. -/
theorem curvedRoot_spec_right
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hx : a < w.re)
    (hχ : ∀ y ∈ Ioo (-b) b,
      χ y < w.re) :
    rootSpec a b w
      (curvedRoot a b χ w) := by

  have hA : w ≠ cartPoint a b := by
    intro E
    have H := congrArg Complex.re E
    rw [cartPoint_re] at H
    linarith

  have hB : w ≠ cartPoint a (-b) := by
    intro E
    have H := congrArg Complex.re E
    rw [cartPoint_re] at H
    linarith

  have hJ : w ∉ oldSlit a b := by
    intro H
    exact (ne_of_gt hx) H.1

  have hU : w ∉ betweenCuts a b χ := by
    intro H
    exact (lt_asymm
      (hχ w.im H.1) H.2.2)

  have he :
      curvedRoot a b χ w =
        principalTrace a b w := by
    unfold curvedRoot principalTrace
    rw [gamma_outside_cuts hb hJ hU]

  have hpos :
      0 < (curvedRoot a b χ w).re := by
    rw [he]
    exact principalTrace_re_pos_right hx

  have hsq :
      curvedRoot a b χ w ^ 2 =
        radicand a b w := by
    rw [curvedRoot_square hA hB]
    calc
      _ = (w-(a:ℂ))^2 -
          (b:ℂ)^2*Complex.I^2 := by
        unfold cartPoint
        push_cast
        ring
      _ = _ := by
        rw [Complex.I_sq]
        unfold radicand
        ring

  refine ⟨hsq,?_⟩

  exact positive_root_gap hb
    (show 0 < (w-(a:ℂ)).re by
      simpa [Complex.sub_re] using
        sub_pos.mpr hx)
    hpos hsq

/-! The value of the previously evaluated
vertical integral is transported to K. -/

theorem curved_cauchy_identity_right
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b,
      |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a) :

    IntervalIntegrable
      (curvedPlusDensity a b χ χ' w)
      volume (-b) b ∧

    (∫ y in (-b)..b,
      curvedPlusDensity a b χ χ' w y) /
      (2*(Real.pi:ℂ)*Complex.I) =
      (2*curvedRoot a b χ w)⁻¹ := by

  have h0 : (0:ℝ) ∈ Ioo (-b) b :=
    ⟨by linarith,hb⟩

  have haM : a ≤ M :=
    (hχ 0 h0).1.le.trans (hχ 0 h0).2

  have hx : a < w.re := by
    linarith

  have hχright :
      ∀ y ∈ Ioo (-b) b,
        χ y < w.re := by
    intro y hy
    linarith [(hχ y hy).2]

  have hspec :=
    curvedRoot_spec_right
      (χ := χ) hb hx hχright

  have hoff :
      ∀ x ∈ Icc (-1:ℝ) 1,
        w ≠ verticalPoint a b x := by

    intro x _ E

    have H := congrArg Complex.re E

    rw [verticalPoint_cart,
      cartPoint_re] at H

    linarith

  obtain ⟨T,hTsq,hgap,hi,hval⟩ :=
    vertical_cauchy_off_slit hb hoff

  have hTspec : rootSpec a b w T :=
    ⟨hTsq,hgap⟩

  have hTeq :
      T = curvedRoot a b χ w :=
    rootSpec_unique hb hTspec hspec

  have hD :=
    curved_cauchy_eq_vertical
      hb hσ hM hχ hd hc hcont
      hL hleft hright

  refine ⟨hD.1,?_⟩

  rw [hD.2.2,
    ← vertical_integral_scaling hb]

  rw [hTeq] at hval

  exact hval

#print axioms stripRoot_vertical_scaled
#print axioms verticalKernel_eq_scaled
#print axioms vertical_integral_scaling
#print axioms principalTrace_re_pos_right
#print axioms curvedRoot_spec_right
#print axioms curved_cauchy_identity_right

end

end Nuttall.DeficitI.CurvedCauchyValue
