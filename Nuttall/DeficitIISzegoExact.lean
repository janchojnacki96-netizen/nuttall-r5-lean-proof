import Nuttall.DeficitIISzegoPartialFractions
import Nuttall.DeficitIISzegoHomotopyGeometry
import Nuttall.DeficitILowerEndpointGraph
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Interval Topology

noncomputable section

/-- Literal unit-log Szego exponent on the upper
exterior, using the same physical curved root. -/
theorem tempoSzego_unit_log_exact
    {a b u h M L : ℝ} {χ χ' : ℝ → ℝ}
    {w : ℂ}
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hmid : 0 < χ 0)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a)
    (hw : b < w.im) :
    szegoExponent a b χ χ' Complex.log w =
      Complex.log (u : ℂ)/2 +
        Complex.log
          (1-rootSheet a u w
            (curvedRoot a b χ w)) := by

  let T := curvedRoot a b χ w
  let v := rootSheet a u w T
  let S (y : ℝ) := cartPoint (χ y) y
  let P := curvedPlusDensity a b χ χ' w
  let c : ℂ := 2*(Real.pi : ℂ)*I

  have hχin :
      ∀ y ∈ Ioo (-b) b, a < χ y :=
    fun y hy => (hχ y hy).1

  have hwoff : w ∉ curvedCut b χ := by
    intro H
    exact (not_le_of_gt hw) H.1.2

  have hwim : w.im ≠ 0 :=
    (hb.trans hw).ne'

  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith

  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.im H
    rw [cartPoint_im] at H'
    linarith

  have hTne : T ≠ 0 :=
    curvedRoot_ne_zero hB

  have hT2 : T^2 = radicand a b w :=
    tempoCurvedRoot_radicand hA hB

  have hvim : v.im ≠ 0 :=
    rootSheet_im_ne_zero hu hb hwim hT2

  have hv : v ≠ 0 := by
    intro H
    exact hvim (by rw [H,Complex.zero_im])

  have huC : (u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  -- Recover the two exact sheet relations
  -- from the defining root, not as assumptions.

  have hbC :
      (b : ℂ)^2 = 4*(u : ℂ)*(h : ℂ) := by
    exact_mod_cast hb2

  have hsquare :
      T^2 = (w-(a : ℂ))^2 +
        4*(u : ℂ)*(h : ℂ) := by
    simpa only [radicand,hbC] using hT2

  have hvdef :
      2*(u : ℂ)*v = (a : ℂ)-w+T := by
    dsimp only [v,rootSheet]
    field_simp [huC] <;> ring

  have hprod :
      v*(T+(w-(a : ℂ))) = 2*(h : ℂ) := by

    apply mul_left_cancel₀
      (show 2*(u : ℂ) ≠ 0 from
        mul_ne_zero (by norm_num) huC)

    calc
      _ = (2*(u : ℂ)*v)*(T+(w-(a : ℂ))) := by
        ring
      _ = _ := by
        rw [hvdef]
        linear_combination hsquare

  have hdiv :
      T+(w-(a : ℂ)) = 2*(h : ℂ)/v := by
    apply (eq_div_iff hv).mpr
    rw [mul_comm]
    exact hprod

  have hwgeom :
      w = (a : ℂ)-(u : ℂ)*v+(h : ℂ)/v := by
    linear_combination
      (1/2 : ℂ)*hvdef+(1/2 : ℂ)*hdiv

  have hTgeom :
      T = (u : ℂ)*v+(h : ℂ)/v := by
    linear_combination
      (1/2 : ℂ)*hdiv-(1/2 : ℂ)*hvdef

  -- Literal integrability and logarithm clearance.

  have hP : IntervalIntegrable P volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt
      hb hcont hχin hc hL hwoff).1

  have hS : ContinuousOn S (Icc (-b) b) := by
    unfold S cartPoint
    exact
      (Complex.continuous_ofReal.comp_continuousOn
        hcont).add
          (continuousOn_const.mul
            Complex.continuous_ofReal.continuousOn)

  obtain ⟨δ,hδ,C,hclear,hbound⟩ :=
    tempoSzegoHomotopy_clearance
      hb hu hh ha hmid hcont

  let F (r : ℝ) : ℂ :=
    T*((∫ y in (-b)..b,
      Complex.log (tempoSzegoDen a u h r (S y)) *
        P y)/c)

  let F' (r : ℝ) : ℂ :=
    T*((∫ y in (-b)..b,
      tempoSzegoSlope a u h r (S y) *
        P y)/c)

  let G (r : ℝ) : ℂ :=
    Complex.log (1-(r : ℂ)*v)

  have hFder (r : ℝ)
      (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (F' r) r := by

    have H :=
      tempoSzego_logIntegral_hasDerivAt
        S P hb hδ hr hS hP hclear hbound

    exact (H.div_const c).const_mul T

  -- The second logarithm uses its principal branch.
  -- v.im != 0 excludes the cut for every r != 0.

  have hslit (r : ℝ) :
      1-(r : ℂ)*v ∈ Complex.slitPlane := by

    apply Complex.mem_slitPlane_iff.mpr

    by_cases hr : r=0
    · left
      simp [hr]
    · right
      have hi :
          (1-(r : ℂ)*v).im = -(r*v.im) := by
        simp [Complex.sub_im,Complex.mul_im]

      rw [hi]
      exact neg_ne_zero.mpr (mul_ne_zero hr hvim)

  have hGder (r : ℝ) :
      HasDerivAt G
        (-v/(1-(r : ℂ)*v)) r := by

    have hrCast :
        HasDerivAt
          (fun x : ℝ => (x : ℂ)) 1 r := by
      simpa using (hasDerivAt_id' r).ofReal_comp

    have harg :
        HasDerivAt
          (fun x : ℝ => 1-(x : ℂ)*v)
          (-v) r := by
      simpa only [one_mul] using
        (hrCast.mul_const v).const_sub (1 : ℂ)

    exact harg.clog_real (hslit r)

  -- Apply D16b at the actual negative pole.

  have hInterior (r : ℝ)
      (hr : r ∈ Ioo (0 : ℝ) 1) :
      F' r = -v/(1-(r : ℂ)*v) := by

    let ζ : ℂ :=
      (tempoSzegoPole a u h r : ℝ)

    have hrC : (r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hr.1.ne'

    have hζ :
        ζ = (a : ℂ)-(u : ℂ)/(r : ℂ) +
          (h : ℂ)*(r : ℂ) := by
      simp only [ζ,tempoSzegoPole,
        Complex.ofReal_add,Complex.ofReal_sub,
        Complex.ofReal_div,Complex.ofReal_mul]

    have hpole :
        tempoSzegoPole a u h r =
          (r-1)*(u/r+h) := by
      unfold tempoSzegoPole
      rw [ha]
      field_simp [hr.1.ne'] <;> ring

    have hpole0 :
        tempoSzegoPole a u h r ≤ 0 := by
      rw [hpole]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hr.2.le) (add_nonneg (div_nonneg hu.le hr.1.le) hh.le)

    have hζoff : ζ ∉ curvedCut b χ := by
      intro H
      change ζ.im ∈ Icc (-b) b ∧
        ζ.re = χ ζ.im at H
      simp only [ζ,Complex.ofReal_im,
        Complex.ofReal_re] at H
      linarith only [H.2,hpole0,hmid]

    have hwζ : w-ζ ≠ 0 := by
      intro H
      have H' := congrArg Complex.im H
      simp only [Complex.sub_im,ζ,
        Complex.ofReal_im,Complex.zero_im,
        sub_zero] at H'
      exact hwim H'

    have hroot :
        curvedRoot a b χ ζ =
          -((u/r+h*r : ℝ) : ℂ) :=
      tempoSzegoPole_root
        hb hu hh ha hb2 hr.1 hr.2.le
        hcont hleft hright hχin hmid

    have hrootC :
        curvedRoot a b χ ζ =
          -((u : ℂ)/(r : ℂ)+(h : ℂ)*(r : ℂ)) := by
      simpa only [Complex.ofReal_add,
        Complex.ofReal_div,Complex.ofReal_mul]
        using hroot

    have hrootne : curvedRoot a b χ ζ ≠ 0 := by
      rw [hroot]
      exact neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr
          (add_pos_of_pos_of_nonneg (div_pos hu hr.1) (mul_nonneg hh.le hr.1.le)).ne')

    have H :=
      tempoSzego_integrated_slope
        hb hχ hd hc hcont hL hleft hright
        hrC hwoff hζoff hwζ hζ

    calc
      F' r =
          1/(2*(r : ℂ)) -
            (((u : ℂ)+(h : ℂ)*(r : ℂ)^2) /
              (2*(r : ℂ)^2*(w-ζ))) *
              (1-T/curvedRoot a b χ ζ) := by

        simpa only [F',tempoSzegoSlope,
          tempoSzegoDen,S,P,c,T] using H

      _ = _ :=
        tempoSzego_homotopy_slope_reduce
          hrC hv hwζ
          (Complex.slitPlane_ne_zero (hslit r))
          hrootne hwgeom hTgeom hζ hrootC

  -- FTC on the interior: no division by r at r=0.

  let D (r : ℝ) := F r-G r

  have hDcont :
      ContinuousOn D (Icc (0 : ℝ) 1) := by

    intro r hr
    exact ((hFder r hr).continuousAt.sub
      (hGder r).continuousAt).continuousWithinAt

  have hDder :
      ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt D 0 r := by

    intro r hr

    have H :=
      (hFder r ⟨hr.1.le,hr.2.le⟩).sub
        (hGder r)

    rw [hInterior r hr,sub_self] at H
    exact H

  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := D) (f' := fun _ : ℝ => (0 : ℂ))
      (by norm_num : (0 : ℝ) ≤ 1)
      hDcont hDder intervalIntegrable_const

  have hEq : D 1 = D 0 := by
    have H : (0 : ℂ) = D 1-D 0 := by
      simpa using hFTC
    exact sub_eq_zero.mp H.symm

  -- Exact endpoint normalization.

  have hC :=
    curvedCauchyIntegral_eq_curvedRoot_inv
      hb hχ hd hc hcont hL hleft hright

  have hCw :
      ((∫ y in (-b)..b,P y)/c) = (2*T)⁻¹ :=
    hC hwoff

  have hden0 (s : ℂ) :
      tempoSzegoDen a u h 0 s = (u : ℂ) := by
    simp [tempoSzegoDen]

  have hF0 : F 0 = Complex.log (u : ℂ)/2 := by

    unfold F
    simp_rw [hden0]
    rw [intervalIntegral.integral_const_mul]

    calc
      _ = T*(Complex.log (u : ℂ) *
          ((∫ y in (-b)..b,P y)/c)) := by ring
      _ = _ := by
        rw [hCw]
        field_simp [hTne] <;> ring

  have hden1 (s : ℂ) :
      tempoSzegoDen a u h 1 s = s := by
    unfold tempoSzegoDen
    rw [ha]
    push_cast
    ring

  have hF1 :
      F 1 = szegoExponent a b χ χ' Complex.log w := by
    unfold F
    simp_rw [hden1]
    rfl

  have hG0 : G 0 = 0 := by
    simp [G]

  have hG1 : G 1 = Complex.log (1-v) := by
    simp [G]

  change F 1-G 1 = F 0-G 0 at hEq
  rw [hF1,hF0,hG1,hG0,sub_zero] at hEq

  exact (sub_eq_iff_eq_add).mp hEq

/-- Tempo (19a), now with the literal logarithmic
identity proved rather than supplied. -/
theorem tempoSzego_literal_exact
    {a b u h M L : ℝ} {χ χ' : ℝ → ℝ}
    {w : ℂ}
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hmid : 0 < χ 0)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a)
    (hw : b < w.im) :
    szegoFunction a b χ χ'
      (fun s => (7/4 : ℂ)*Complex.log s) w =
        Complex.exp
          ((7/8 : ℂ)*Complex.log (u : ℂ) +
            (7/4 : ℂ)*Complex.log
              (1-rootSheet a u w
                (curvedRoot a b χ w))) := by

  exact tempoSzego_literal_from_unit_log
    a b u χ χ' w
    (rootSheet a u w (curvedRoot a b χ w))
    (tempoSzego_unit_log_exact
      hb hu hh ha hb2 hmid hχ hd hc
      hcont hL hleft hright hw)

end

end Nuttall.DeficitII
