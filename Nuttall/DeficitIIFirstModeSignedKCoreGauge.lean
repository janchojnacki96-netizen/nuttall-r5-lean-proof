import Nuttall.DeficitIActualKScaledMellinCoreCoefficient
import Nuttall.DeficitIIFirstModeSector
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph

noncomputable section

set_option autoImplicit false

/-- Two factors in the same strict imaginary
    half-plane, whose product retains that
    imaginary sign, cannot wrap the principal
    argument through the negative real axis. -/
private theorem b42_common_im_arg_sum
    {x y : ℂ}
    (hx : x ∈ slitPlane)
    (hy : y ∈ slitPlane)
    (hIm : (x*y).im=x.im+y.im)
    (hSign :
      (0 < x.im ∧ 0 < y.im) ∨
      (x.im < 0 ∧ y.im < 0)) :
    x.arg+y.arg ∈ Ioc (-Real.pi) Real.pi := by

  have hx₀ : x ≠ 0 :=
    Complex.slitPlane_ne_zero hx

  have hy₀ : y ≠ 0 :=
    Complex.slitPlane_ne_zero hy

  have hxN : 0 < ‖x‖ :=
    norm_pos_iff.mpr hx₀

  have hyN : 0 < ‖y‖ :=
    norm_pos_iff.mpr hy₀

  have hSin :
      Real.sin (x.arg+y.arg) =
        (x*y).im/(‖x‖*‖y‖) := by

    simp only [Real.sin_add,Complex.sin_arg,
      Complex.cos_arg hx₀,
      Complex.cos_arg hy₀,Complex.mul_im]

    field_simp [hxN.ne',hyN.ne'] <;> ring

  rcases hSign with ⟨hxi,hyi⟩ | ⟨hxi,hyi⟩

  · -- Both factors in the upper half-plane.

    have hAx : 0 ≤ x.arg :=
      Complex.arg_nonneg_iff.mpr hxi.le

    have hAy : 0 ≤ y.arg :=
      Complex.arg_nonneg_iff.mpr hyi.le

    have hBx : x.arg < Real.pi :=
      Complex.arg_lt_pi_iff.mpr
        (Or.inr hxi.ne')

    have hBy : y.arg < Real.pi :=
      Complex.arg_lt_pi_iff.mpr
        (Or.inr hyi.ne')

    have hS : 0 < Real.sin (x.arg+y.arg) := by
      rw [hSin,hIm]
      exact div_pos (add_pos hxi hyi)
        (mul_pos hxN hyN)

    refine ⟨?_,?_⟩

    · linarith only [hAx,hAy,Real.pi_pos]

    · by_contra! hBad

      have hNeg :=
        Real.sin_pos_of_pos_of_lt_pi
          (show 0 < x.arg+y.arg-Real.pi by
            linarith only [hBad])
          (show x.arg+y.arg-Real.pi < Real.pi by
            linarith only [hBx,hBy])

      rw [Real.sin_sub_pi] at hNeg

      linarith only [hS,hNeg]

  · -- Both factors in the lower half-plane.

    have hAx : x.arg < 0 :=
      Complex.arg_neg_iff.mpr hxi

    have hAy : y.arg < 0 :=
      Complex.arg_neg_iff.mpr hyi

    have hS : Real.sin (x.arg+y.arg) < 0 := by
      rw [hSin,hIm]
      exact div_neg_of_neg_of_pos
        (add_neg hxi hyi)
        (mul_pos hxN hyN)

    refine ⟨?_,?_⟩

    · by_contra! hBad

      have hPos :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (show x.arg+y.arg+Real.pi ≤ 0 by
            linarith only [hBad])
          (show -Real.pi ≤
              x.arg+y.arg+Real.pi by
            linarith only [
              Complex.neg_pi_lt_arg x,
              Complex.neg_pi_lt_arg y])

      rw [Real.sin_add_pi] at hPos

      linarith only [hS,hPos]

    · linarith only [hAx,hAy,Real.pi_pos]

set_option maxHeartbeats 1800000 in
/-- Signed complementary logarithms.

    Unlike actual_K_complementary_logs,
    this theorem needs no positive real-part
    condition on the physical point.

    It also exports the two actual slit guards
    needed for subsequent ordinary bank limits. -/
theorem signed_K_complementary_logs
    {u h : ℝ} {w v₁ v₂ : ℂ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hw : w ∈ slitPlane)
    (hvp : v₁*v₂= -(h:ℂ)/(u:ℂ))
    (hprod :
      (1-v₁)*(1-v₂)=w/(u:ℂ)) :
    (1-v₁) ∈ slitPlane ∧
    (1-v₂) ∈ slitPlane ∧
    Complex.log (1-v₁)+Complex.log (1-v₂) =
      Complex.log w-(Real.log u:ℂ) := by

  let x := 1-v₁
  let y := 1-v₂

  have hk : 0 < h/u :=
    div_pos hh hu

  have hvp' :
      v₁*v₂= -((h/u:ℝ):ℂ) := by
    simpa only [Complex.ofReal_div,neg_div]
      using hvp

  have hn : -((h/u:ℝ):ℂ) ≠ 0 :=
    neg_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr hk.ne')

  have hv₁ : v₁ ≠ 0 := by
    intro he
    apply hn
    rw [←hvp',he,zero_mul]

  have hv₂ :
      v₂= -((h/u:ℝ):ℂ)*v₁⁻¹ := by

    rw [←hvp',mul_comm v₁ v₂,mul_assoc,
      mul_inv_cancel₀ hv₁,mul_one]

  have hNS : 0 < Complex.normSq v₁ :=
    Complex.normSq_pos.mpr hv₁

  -- Both saddle roots have imaginary
  -- parts of the same sign.

  have hIm₂ :
      v₂.im =
        (h/u)*(v₁.im/Complex.normSq v₁) := by

    rw [hv₂,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,
      Complex.inv_im]

    ring

  have hxi : x.im = -v₁.im := by
    simp [x,Complex.sub_im]

  have hyi : y.im = -v₂.im := by
    simp [y,Complex.sub_im]

  -- Their complementary factors satisfy
  -- an exact identity with a REAL constant.

  have hxy :
      (x-1)*(y-1)= -((h/u:ℝ):ℂ) := by

    dsimp only [x,y]

    linear_combination hvp'

  have hProdIm :
      (x*y).im=x.im+y.im := by

    have he :
        x*y=x+y-1-((h/u:ℝ):ℂ) := by

      dsimp only [x,y]

      linear_combination hvp'

    rw [he]

    simp only [Complex.sub_im,Complex.add_im,
      Complex.one_im,Complex.ofReal_im,sub_zero]

  -- Establish the actual branch guards and
  -- the additive principal-argument condition.

  have hBanks :
      x ∈ slitPlane ∧
      y ∈ slitPlane ∧
      x.arg+y.arg ∈ Ioc (-Real.pi) Real.pi := by

    rcases lt_trichotomy v₁.im 0 with
      hneg | hzero | hpos

    · have hX : 0 < x.im := by
        rw [hxi]
        exact neg_pos.mpr hneg

      have hY : 0 < y.im := by
        rw [hyi,hIm₂]
        exact neg_pos.mpr
          (mul_neg_of_pos_of_neg hk
            (div_neg_of_neg_of_pos hneg hNS))

      have hXS : x ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inr hX.ne')

      have hYS : y ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inr hY.ne')

      exact ⟨hXS,hYS,
        b42_common_im_arg_sum
          hXS hYS hProdIm
          (Or.inl ⟨hX,hY⟩)⟩

    · -- Real case: the slit guard forces
      -- w to be strictly positive real.

      have hv₂zero : v₂.im=0 := by
        rw [hIm₂,hzero,zero_div,mul_zero]

      have hxzero : x.im=0 := by
        rw [hxi,hzero,neg_zero]

      have hyzero : y.im=0 := by
        rw [hyi,hv₂zero,neg_zero]

      have hWI : w.im/u=0 := by

        have he := congrArg Complex.im hprod

        change (x*y).im=(w/(u:ℂ)).im at he

        rw [hProdIm,hxzero,hyzero,zero_add,
          Complex.div_ofReal_im] at he

        exact he.symm

      have hwzero : w.im=0 := by
        by_contra he
        exact (div_ne_zero he hu.ne') hWI

      have hwPos : 0 < w.re :=
        (Complex.mem_slitPlane_iff.mp hw).resolve_right
          (fun he => he hwzero)

      have hp : 0 < (x*y).re := by
        change 0 < ((1-v₁)*(1-v₂)).re
        rw [hprod,Complex.div_ofReal_re]
        exact div_pos hwPos hu

      obtain ⟨hxPos,hyPos⟩ :=
        right_real_part_of_complementary_saddle_factors
          hk hxy hp

      have hXS : x ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inl hxPos)

      have hYS : y ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inl hyPos)

      refine ⟨hXS,hYS,?_⟩

      rw [Complex.arg_eq_zero_iff.mpr
          ⟨hxPos.le,hxzero⟩,
        Complex.arg_eq_zero_iff.mpr
          ⟨hyPos.le,hyzero⟩,
        add_zero]

      exact ⟨by linarith only [Real.pi_pos],
        Real.pi_pos.le⟩

    · have hX : x.im < 0 := by
        rw [hxi]
        exact neg_neg_of_pos hpos

      have hY : y.im < 0 := by
        rw [hyi,hIm₂]
        exact neg_neg_of_pos
          (mul_pos hk (div_pos hpos hNS))

      have hXS : x ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inr hX.ne)

      have hYS : y ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inr hY.ne)

      exact ⟨hXS,hYS,
        b42_common_im_arg_sum
          hXS hYS hProdIm
          (Or.inr ⟨hX,hY⟩)⟩

  obtain ⟨hxS,hyS,hArgs⟩ := hBanks

  have hx₀ := Complex.slitPlane_ne_zero hxS
  have hy₀ := Complex.slitPlane_ne_zero hyS

  have hLog :=
    (Complex.log_mul_eq_add_log_iff
      hx₀ hy₀).mpr hArgs

  have hw₀ := Complex.slitPlane_ne_zero hw

  have huC : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hwu : w=(u:ℂ)*(w/(u:ℂ)) := by
    field_simp [huC]

  have hScale :=
    (congrArg Complex.log hwu).trans
      (Complex.log_ofReal_mul hu
        (div_ne_zero hw₀ huC))

  refine ⟨hxS,hyS,?_⟩

  change Complex.log x+Complex.log y=_

  rw [←hLog,
    show x*y=w/(u:ℂ) from hprod,
    hScale]

  ring

set_option maxHeartbeats 1800000 in
/-- Signed two-sheet exponential identity.

    The complementary logarithms add exactly.
    The possible period in log v is killed by
    the integer relation q*lambda=p. -/
theorem signed_K_two_sheet_exp_gauge
    {q p : ℕ}
    {a u h R lam ε C : ℝ}
    {w v₁ v₂ : ℂ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hw : w ∈ slitPlane)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hvp : v₁*v₂= -(h:ℂ)/(u:ℂ))
    (hprod :
      (1-v₁)*(1-v₂)=w/(u:ℂ))
    (hsum :
      (u:ℂ)*(v₁+v₂)=(a:ℂ)-w)
    (hR : 2/R=1+ε*(Real.log u+1-C)) :
    Complex.exp ((q:ℂ)*(
      localG u h R lam ε w v₁+
      localG u h R lam ε w v₂-
      upperVerticalGConstant a u h R lam ε)) =
    Complex.exp ((q:ℂ)*
      upperVerticalPotential C ε w) := by

  let L := (Real.log h:ℂ)-
    (Real.log u:ℂ)-(Real.pi:ℂ)*I

  let J := Complex.log v₁+
    Complex.log v₂-L

  have hL :=
    (signed_K_complementary_logs
      hu hh hw hvp hprod).2.2

  have hn : -(h:ℂ)/(u:ℂ) ≠ 0 :=
    div_ne_zero
      (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr hh.ne'))
      (Complex.ofReal_ne_zero.mpr hu.ne')

  have h₁ : v₁ ≠ 0 :=
    fun e => hn (by rw [←hvp,e,zero_mul])

  have h₂ : v₂ ≠ 0 :=
    fun e => hn (by rw [←hvp,e,mul_zero])

  have hEL : Complex.exp L= -(h:ℂ)/(u:ℂ) := by

    dsimp only [L]

    rw [Complex.exp_sub,Complex.exp_sub,
      Complex.exp_pi_mul_I,
      ←Complex.ofReal_exp,←Complex.ofReal_exp,
      Real.exp_log hh,Real.exp_log hu]

    ring_nf

  -- No additive principal-log assertion
  -- is made for v1 and v2.

  have hEJ : Complex.exp J=1 := by

    dsimp only [J]

    rw [Complex.exp_sub,Complex.exp_add,
      Complex.exp_log h₁,Complex.exp_log h₂,
      hEL,hvp,div_self hn]

  have hRc :
      (2:ℂ)/(R:ℂ) =
        1+(ε:ℂ)*((Real.log u:ℂ)+1-(C:ℂ)) := by

    exact_mod_cast hR

  have hDc :
      (q:ℂ)*(lam:ℂ)=(p:ℂ) := by
    exact_mod_cast hDegree

  -- Same checked phase algebra as Deficit I,
  -- now with the signed complementary logs.

  have hSum :
      (q:ℂ)*(
        localG u h R lam ε w v₁+
        localG u h R lam ε w v₂-
        upperVerticalGConstant a u h R lam ε) =
      (q:ℂ)*upperVerticalPotential C ε w-
        (p:ℂ)*J := by

    unfold localG upperVerticalPotential
      upperVerticalGConstant J L

    push_cast

    linear_combination
      (q:ℂ)*(
        ((2:ℂ)/(R:ℂ)-(ε:ℂ))*hsum+
        (2-(ε:ℂ)*w)*hL-w*hRc) -
      (Complex.log v₁+Complex.log v₂-
        ((Real.log h:ℂ)-(Real.log u:ℂ)-
          (Real.pi:ℂ)*I))*hDc

  rw [hSum,Complex.exp_sub]

  simp only [Complex.exp_nat_mul,hEJ,
    one_pow,div_one]

set_option maxHeartbeats 1200000 in
/-- Exact first-mode core coefficient on the
    signed physical slit plane.

    This is the literal first weight,
    not a full-theta approximation. -/
theorem firstMode_two_sheet_core_coefficient_signed
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    {w T : ℂ}
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)
    (hw : w ∈ slitPlane)
    (hT : T^2=(w-(a:ℂ))^2+(b:ℂ)^2)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR :
      2/R=1+ε*(Real.log u+1-
        (9/4-2*Real.log 2))) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let tE := Complex.exp ((q:ℂ)*(
      localG u h R lam ε w
        (rootSheet a u w T)-ell/2))

    let tW := Complex.exp ((q:ℂ)*(
      localG u h R lam ε w
        (rootSheet a u w (-T))-ell/2))

    firstModeWeight q d ε w*tE*tW =
      firstModePrefactor d w := by

  intro ell tE tW

  obtain ⟨hvp,hprod,hsum⟩ :=
    actual_two_rootSheet_products
      hu ha hb₂ hT

  have hExp :=
    signed_K_two_sheet_exp_gauge
      hu hh hw hDegree
      hvp hprod hsum hR

  have hGauge :
      tE*tW =
        Complex.exp ((q:ℂ)*
          physicalMellinPotential ε w) := by

    calc
      _ = Complex.exp ((q:ℂ)*(
          localG u h R lam ε w
            (rootSheet a u w T)+
          localG u h R lam ε w
            (rootSheet a u w (-T))-ell)) := by

        dsimp only [tE,tW]

        rw [←Complex.exp_add]

        congr 1

        ring

      _ = _ := hExp

  calc
    _ = firstModeWeight q d ε w*(tE*tW) :=
      mul_assoc _ _ _

    _ = firstModePrefactor d w := by

      rw [hGauge]

      unfold firstModeWeight

      rw [mul_assoc,←Complex.exp_add,
        neg_add_cancel,Complex.exp_zero,mul_one]

end
end Nuttall.DeficitII
