import Nuttall.DeficitIICorrectionLipschitzFTC
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval Topology NNReal

noncomputable section

set_option autoImplicit false

/-- Finite contour identity with the actual
    correction graph and oriented connectors.

    No pointwise differentiability of the
    maximum is assumed. -/
theorem correctionMoment_rectangle_eq
    {d ε b xstar x₀ xmax T : ℝ}
    {χ : ℝ → ℝ} {L : ℝ≥0}
    (q j : ℕ)
    (hd : 0 < d)
    (hdom : 1 < d*x₀)
    (hb : 0 ≤ b)
    (hT : b < T)
    (h₀ : x₀ ≤ xstar)
    (hmax : xstar ≤ xmax)
    (hχcap : ∀ y ∈ Icc (-b) b,
      χ y+ε^6 ≤ xmax)
    (hχlip : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (L:ℝ)*|u-v|)
    (hlo : χ (-b)+ε^6 ≤ xstar)
    (hhi : χ b+ε^6 ≤ xstar) :
    let G := correctionMomentIntegrand q j d ε
    let γ := correctionPoint b xstar ε χ
    (∫ y in (-T)..T,
      correctionPathDensity G γ y) -
      (∫ y in (-T)..T,
        G (cartPoint x₀ y)*I) =
      (∫ x in x₀..xstar, G (cartPoint x T)) -
      (∫ x in x₀..xstar, G (cartPoint x (-T))) := by

  intro G γ

  have hT₀ : 0 ≤ T := hb.trans hT.le

  have horder : -T ≤ T := by linarith

  let S : Set ℂ :=
    {z | z.re ∈ Icc x₀ xmax ∧
      z.im ∈ Icc (-T) T}

  have hSc : IsCompact S := by
    change IsCompact
      (Icc x₀ xmax ×ℂ Icc (-T) T)
    exact isCompact_Icc.reProdIm isCompact_Icc

  have hSv : Convex ℝ S := by

    change Convex ℝ
      (({z : ℂ | x₀ ≤ z.re} ∩
        {z : ℂ | z.re ≤ xmax}) ∩
       ({z : ℂ | -T ≤ z.im} ∩
        {z : ℂ | z.im ≤ T}))

    exact
      ((convex_halfSpace_re_ge x₀).inter
        (convex_halfSpace_re_le xmax)).inter
        ((convex_halfSpace_im_ge (-T)).inter
          (convex_halfSpace_im_le T))

  obtain ⟨U,P,hbox,hU,hP⟩ :=
    correctionMoment_primitive_box
      hd hdom (h₀.trans hmax) hT₀ q j ε

  have hPS : ∀ z ∈ S, HasDerivAt P (G z) z :=
    fun z hz => hP z (hbox hz)

  have hGS : ContinuousOn G S :=
    (correctionMoment_analyticOnNhd
      hd q j ε).differentiableOn.continuousOn.mono
        (fun z hz => hU (hbox hz))

  have hγLip : LipschitzWith (L+1) γ :=
    correctionPoint_lipschitzWith hb hχlip

  have hγmap :
      MapsTo γ (uIcc (-T) T) S := by

    intro y hy

    rw [uIcc_of_le horder] at hy

    change (γ y).re ∈ Icc x₀ xmax ∧
      (γ y).im ∈ Icc (-T) T

    refine
      ⟨correctionPoint_re_mem
        hb h₀ hmax hχcap y, ?_⟩

    simpa [γ, correctionPoint] using hy

  have hΓ :=
    (primitive_FTC_lipschitz_path
      hSc hSv hGS hPS hγLip hγmap).2

  have hEndPlus : γ T = cartPoint xstar T := by
    apply correctionPoint_eq_vertical_outside
      hb hlo hhi
    simpa [abs_of_nonneg hT₀] using hT

  have hEndMinus : γ (-T) = cartPoint xstar (-T) := by
    apply correctionPoint_eq_vertical_outside
      hb hlo hhi
    simpa [abs_of_nonneg hT₀] using hT

  rw [hEndPlus, hEndMinus] at hΓ

  have hVmap :
      MapsTo (cartPoint x₀)
        (uIcc (-T) T) S := by

    intro y hy

    rw [uIcc_of_le horder] at hy

    change (cartPoint x₀ y).re ∈ Icc x₀ xmax ∧
      (cartPoint x₀ y).im ∈ Icc (-T) T

    simpa using
      And.intro
        (show x₀ ∈ Icc x₀ xmax from
          ⟨le_rfl,h₀.trans hmax⟩)
        hy

  have hVC :
      Continuous (cartPoint x₀) := by
    unfold cartPoint
    fun_prop

  have hVI :
      IntervalIntegrable
        (fun y => G (cartPoint x₀ y)*I)
        volume (-T) T :=

    ((hGS.comp hVC.continuousOn hVmap).mul
      continuousOn_const).intervalIntegrable

  have hV :
      (∫ y in (-T)..T,
        G (cartPoint x₀ y)*I) =
        P (cartPoint x₀ T) -
          P (cartPoint x₀ (-T)) := by

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => P (cartPoint x₀ y))

    · intro y hy

      exact
        (hPS _ (hVmap hy)).comp
          (h := cartPoint x₀) y
          (vertical_hasDerivAt x₀ y)

    · exact hVI

  have hHoriz (Y : ℝ)
      (hY : Y ∈ Icc (-T) T) :
      (∫ x in x₀..xstar,
        G (cartPoint x Y)) =
        P (cartPoint xstar Y) -
          P (cartPoint x₀ Y) := by

    have hmap :
        MapsTo (fun x => cartPoint x Y)
          (uIcc x₀ xstar) S := by

      intro x hx

      rw [uIcc_of_le h₀] at hx

      change
        (cartPoint x Y).re ∈ Icc x₀ xmax ∧
        (cartPoint x Y).im ∈ Icc (-T) T

      simpa using
        And.intro
          (show x ∈ Icc x₀ xmax from
            ⟨hx.1,hx.2.trans hmax⟩)
          hY

    have hc : Continuous
        (fun x => cartPoint x Y) := by
      unfold cartPoint
      fun_prop

    have hI :
        IntervalIntegrable
          (fun x => G (cartPoint x Y))
          volume x₀ xstar :=
      (hGS.comp hc.continuousOn hmap).intervalIntegrable

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => P (cartPoint x Y))

    · intro x hx

      simpa only [mul_one, Function.comp_def] using
        (hPS _ (hmap hx)).comp
          (h := fun x => cartPoint x Y)
          x (horizontal_hasDerivAt Y x)

    · exact hI

  have hHPlus :=
    hHoriz T ⟨horder,le_rfl⟩

  have hHMinus :=
    hHoriz (-T) ⟨le_rfl,horder⟩

  rw [hΓ,hV,hHPlus,hHMinus]

  ring

/-- A continuous density with an inverse-square
    bound outside a compact interval is L¹.

    Constants may depend on fixed q,t,j. -/
theorem integrable_of_continuous_invSq_B10
    {f : ℝ → ℂ} {A : ℝ}
    (hc : Continuous f)
    (hA : 0 ≤ A)
    (hTail : ∀ y : ℝ, 1 ≤ |y| →
      ‖f y‖ ≤ A/|y|^2) :
    Integrable f := by

  obtain ⟨B,hB⟩ :=
    (isCompact_Icc
      (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
          hc.continuousOn

  have hB₀ : 0 ≤ B :=
    (norm_nonneg _).trans
      (hB 0 (by norm_num : (0:ℝ) ∈ Icc (-1) 1))

  let C := 2*max A B

  have hMajorant :
      Integrable
        (fun y : ℝ => C*(1+y^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C

  refine hMajorant.mono'
    hc.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)

  by_cases hy : 1 ≤ |y|

  · have hY : 1 ≤ y^2 := by

      have H :=
        pow_le_pow_left₀
          (show (0:ℝ) ≤ 1 by norm_num) hy 2

      simpa only [one_pow,sq_abs] using H

    calc
      ‖f y‖ ≤ A/|y|^2 := hTail y hy

      _ = A/y^2 := by rw [sq_abs]

      _ ≤ C*(1+y^2)⁻¹ := by

        rw [← div_eq_mul_inv]

        apply (div_le_div_iff₀
          (zero_lt_one.trans_le hY)
          (by positivity)).2

        have h₁ : A ≤ A*y^2 := by
          simpa using
            mul_le_mul_of_nonneg_left hY hA

        have h₂ : (2*A)*y^2 ≤ C*y^2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (le_max_left A B) (by norm_num))
            (sq_nonneg _)

        nlinarith only [h₁,h₂]

  · have hy' : |y| ≤ 1 :=
      (lt_of_not_ge hy).le

    have hyB : y ∈ Icc (-1:ℝ) 1 :=
      abs_le.mp hy'

    have hY : y^2 ≤ 1 := by

      have H :=
        pow_le_pow_left₀
          (abs_nonneg y) hy' 2

      simpa only [one_pow,sq_abs] using H

    calc
      ‖f y‖ ≤ B := hB y hyB

      _ ≤ C*(1+y^2)⁻¹ := by

        rw [← div_eq_mul_inv]

        apply (le_div_iff₀
          (show 0 < 1+y^2 by positivity)).2

        have H :=
          mul_le_mul_of_nonneg_left hY hB₀

        have H' : 2*B ≤ C :=
          mul_le_mul_of_nonneg_left
            (le_max_right A B) (by norm_num)

        nlinarith only [H,H']

/-- Global integrability of the actual path
    density, from B7's Lipschitz bound and
    an integrable scalar weight. -/
theorem correctionPathDensity_integrable
    {G : ℂ → ℂ} {γ : ℝ → ℂ} {K : ℝ≥0}
    (hLip : LipschitzWith K γ)
    (hI : Integrable (fun y => G (γ y))) :
    Integrable (correctionPathDensity G γ) := by

  unfold correctionPathDensity

  exact hI.mul_bdd
    (aestronglyMeasurable_deriv γ volume)
    (Eventually.of_forall
      fun y => norm_deriv_le_of_lipschitz hLip)

/-- Independent infinite-limit adapter.
    It retains the correct orientation of
    the two horizontal connectors. -/
theorem correction_wholeLine_eq_of_caps
    {f g : ℝ → ℂ}
    {G : ℂ → ℂ}
    {x₀ xstar b A : ℝ}
    (hf : Integrable f)
    (hg : Integrable g)
    (hA : 0 ≤ A)
    (hrect : ∀ T : ℝ, b < T →
      (∫ y in (-T)..T, f y) -
        (∫ y in (-T)..T, g y) =
      (∫ x in x₀..xstar, G (cartPoint x T)) -
      (∫ x in x₀..xstar, G (cartPoint x (-T))))
    (hcap : ∀ Y : ℝ, 1 ≤ |Y| →
      ∀ x ∈ uIcc x₀ xstar,
        ‖G (cartPoint x Y)‖ ≤ A/|Y|^2) :
    (∫ y : ℝ, f y) = ∫ y : ℝ, g y := by

  let F (T : ℝ) := ∫ y in (-T)..T, f y
  let H (T : ℝ) := ∫ y in (-T)..T, g y

  have hF :
      Tendsto F atTop
        (𝓝 (∫ y : ℝ, f y)) :=
    intervalIntegral_tendsto_integral hf
      tendsto_neg_atTop_atBot tendsto_id

  have hH :
      Tendsto H atTop
        (𝓝 (∫ y : ℝ, g y)) :=
    intervalIntegral_tendsto_integral hg
      tendsto_neg_atTop_atBot tendsto_id

  have hInv :
      Tendsto (fun T : ℝ => T⁻¹)
        atTop (𝓝 0) :=
    tendsto_inv_atTop_zero

  have hE :
      Tendsto
        (fun T : ℝ =>
          2*A*|xstar-x₀|/T^2)
        atTop (𝓝 0) := by

    have H₀ :=
      (hInv.pow 2).const_mul
        (2*A*|xstar-x₀|)

    simpa [div_eq_mul_inv,inv_pow]
      using H₀

  have hZero :
      Tendsto
        (fun T => ‖F T-H T‖)
        atTop (𝓝 0) := by

    refine squeeze_zero'
      (Eventually.of_forall
        fun T => norm_nonneg _)
      ?_ hE

    filter_upwards
      [eventually_gt_atTop (max b 1)]
      with T hT

    have hTb : b < T :=
      (le_max_left b 1).trans_lt hT

    have hT₁ : 1 ≤ T :=
      ((le_max_right b 1).trans_lt hT).le

    have hT₀ : 0 ≤ T := by linarith

    have hPlus :
        1 ≤ |T| := by
      simpa [abs_of_nonneg hT₀] using hT₁

    have hMinus :
        1 ≤ |-T| := by
      simpa [abs_neg] using hPlus

    have HPlus :=
      correction_horizontal_cap
        (G := G) (x₀ := x₀)
        (x₁ := xstar) (y := T)
        (A := A) (hcap T hPlus)

    have HMinus :=
      correction_horizontal_cap
        (G := G) (x₀ := x₀)
        (x₁ := xstar) (y := -T)
        (A := A) (hcap (-T) hMinus)

    change
      ‖(∫ y in (-T)..T, f y) -
        (∫ y in (-T)..T, g y)‖ ≤ _

    rw [hrect T hTb]

    calc
      _ ≤
          ‖∫ x in x₀..xstar,
            G (cartPoint x T)‖ +
          ‖∫ x in x₀..xstar,
            G (cartPoint x (-T))‖ :=
        norm_sub_le _ _

      _ ≤
          A*|xstar-x₀|/|T|^2 +
          A*|xstar-x₀|/|-T|^2 :=
        add_le_add HPlus HMinus

      _ = _ := by
        rw [abs_neg,abs_of_nonneg hT₀]
        ring

  have hLimit := (hF.sub hH).norm

  exact
    sub_eq_zero.mp
      (norm_eq_zero.mp
        (tendsto_nhds_unique hLimit hZero))

/-- Full deformation of the literal correction
    moments from a positive Mellin line to Gamma.

    All infinite integrability and horizontal
    connector limits are derived.

    No determinant nonvanishing hypothesis. -/
theorem correctionMoment_wholeLine_eq
    {q : ℕ} (hq : 0 < q)
    (t : ℝ) (j : ℕ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {b xstar x₀ xmax : ℝ}
    {χ : ℝ → ℝ} {L : ℝ≥0}
    (hb : 0 ≤ b)
    (h₀ : x₀ ≤ xstar)
    (hmax : xstar ≤ xmax) :
    let ε :=
      (mellinW q (Real.pi*Real.exp (4*t))
        hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
    (∀ y ∈ Icc (-b) b,
      χ y+ε^6 ≤ xmax) →
    (∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (L:ℝ)*|u-v|) →
    χ (-b)+ε^6 ≤ xstar →
    χ b+ε^6 ≤ xstar →
    let G := correctionMomentIntegrand q j d ε
    let γ := correctionPoint b xstar ε χ
    Integrable (correctionPathDensity G γ) ∧
    Integrable (fun y => G (cartPoint x₀ y)*I) ∧
    (∫ y : ℝ, correctionPathDensity G γ y) =
      ∫ y : ℝ, G (cartPoint x₀ y)*I := by

  intro ε d hguard hχcap hχlip hlo hhi G γ

  have he : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hdom : 1 < d*x₀ := by
    linarith only [hguard]

  let o : ℂ := ((x₀+xmax+1)/2 : ℝ)
  let r : ℝ := (xmax+1-x₀)/2

  have hr : 0 < r := by
    dsimp [r]
    linarith only [h₀,hmax]

  have hleft : o.re-r = x₀ := by
    simp [o,r]
    <;> ring

  have hguard' : 128 ≤ d*(o.re-r) := by
    rw [hleft]
    exact hguard

  obtain ⟨A,hA,hStrip⟩ :=
    correctionMoment_strip_bound
      hq t j hX
      (o := o) (r := r)
      hr hguard'

  have hstrip
      (w : ℂ)
      (hw : w.re ∈ Icc x₀ xmax)
      (hy : 1 ≤ |w.im|) :
      ‖G w‖ ≤ A/|w.im|^2 := by

    apply hStrip w ?_ hy

    apply abs_le.mpr

    constructor

    · simp [o,r]
      linarith only [hw.1]

    · simp [o,r]
      linarith only [hw.2]

  have hAnalytic :=
    correctionMoment_analyticOnNhd hd q j ε

  have hPos (w : ℂ)
      (hw : x₀ ≤ w.re) :
      w ∈ {z : ℂ | 1 < d*z.re} := by

    change 1 < d*w.re

    exact hdom.trans_le
      (mul_le_mul_of_nonneg_left hw hd.le)

  have hγLip : LipschitzWith (L+1) γ :=
    correctionPoint_lipschitzWith hb hχlip

  have hγRe (y : ℝ) :
      (γ y).re ∈ Icc x₀ xmax :=
    correctionPoint_re_mem
      hb h₀ hmax hχcap y

  have hγIm (y : ℝ) :
      (γ y).im = y := by
    simp [γ,correctionPoint]

  have hΓC :
      Continuous (fun y => G (γ y)) := by

    apply continuous_iff_continuousAt.mpr

    intro y

    exact
      (hAnalytic _ (hPos _ (hγRe y).1)).continuousAt.comp
          hγLip.continuous.continuousAt

  have hΓTail (y : ℝ) (hy : 1 ≤ |y|) :
      ‖G (γ y)‖ ≤ A/|y|^2 := by

    have H := hstrip (γ y) (hγRe y)
      (by simpa only [hγIm] using hy)

    simpa only [hγIm] using H

  have hΓweight :
      Integrable (fun y => G (γ y)) :=
    integrable_of_continuous_invSq_B10
      hΓC hA hΓTail

  have hΓI :
      Integrable (correctionPathDensity G γ) :=
    correctionPathDensity_integrable
      hγLip hΓweight

  have hVC : Continuous (cartPoint x₀) := by
    unfold cartPoint
    fun_prop

  have hLineC :
      Continuous
        (fun y => G (cartPoint x₀ y)) := by

    apply continuous_iff_continuousAt.mpr

    intro y

    have hm : x₀ ≤ (cartPoint x₀ y).re := by
      simp

    exact
      (hAnalytic _ (hPos _ hm)).continuousAt.comp hVC.continuousAt

  have hLineTail
      (y : ℝ) (hy : 1 ≤ |y|) :
      ‖G (cartPoint x₀ y)‖ ≤ A/|y|^2 := by

    have H := hstrip (cartPoint x₀ y)
      (by simp [h₀.trans hmax])
      (by simpa using hy)

    simpa using H

  have hLineI :
      Integrable
        (fun y => G (cartPoint x₀ y)*I) :=
    (integrable_of_continuous_invSq_B10
      hLineC hA hLineTail).mul_const I

  have hcap (Y : ℝ) (hY : 1 ≤ |Y|)
      (x : ℝ) (hx : x ∈ uIcc x₀ xstar) :
      ‖G (cartPoint x Y)‖ ≤ A/|Y|^2 := by

    rw [uIcc_of_le h₀] at hx

    have H := hstrip (cartPoint x Y)
      (by simpa using
        (show x ∈ Icc x₀ xmax from
          ⟨hx.1,hx.2.trans hmax⟩))
      (by simpa using hY)

    simpa using H

  refine ⟨hΓI,hLineI,?_⟩

  refine correction_wholeLine_eq_of_caps (b := b) hΓI hLineI hA ?_ hcap
  intro T hT
  exact
    correctionMoment_rectangle_eq
      q j hd hdom hb hT h₀ hmax
      hχcap hχlip hlo hhi

end
end Nuttall.DeficitII
