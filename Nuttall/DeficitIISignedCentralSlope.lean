import Nuttall.DeficitIISignedCentralPhase
import Nuttall.DeficitIICentralMultiplierCaps
import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIISignedLowerJoinLipschitz
import Nuttall.DeficitIRightStripGlobalGraphRegular
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

open private analytic_real_zeroGraph_via_inverse
  from Nuttall.DeficitIRightStripGlobalGraphRegular

/-- Produce the actual central derivative and
    its uniform bound for A29.

    The zero selector and its uniqueness
    are A18 inputs. The horizontal lower bound
    is local, not a global regularity hypothesis. -/
theorem a30_central_slope_from_zero_sheet
    {e lam ℓ X θ η m : ℝ}

    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)

    (hℓ : 0 < ℓ)
    (hℓX : ℓ < X)
    (haℓ : S.a ≤ ℓ)

    (hθ : 0 < θ)
    (hθ1 : θ < 1)
    (hηb : η ≤ S.b)
    (hOverlap : S.b*θ < η)

    (hm : 0 < m)
    (χ : ℝ → ℝ)

    (hUnique : ∀ y ∈
        Ioo (-(S.b*(1-θ))) (S.b*(1-θ)),
      ∃! x : ℝ,
        x ∈ Ioo ℓ X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          x y = 0)

    (hχ : ∀ y ∈
        Ioo (-(S.b*(1-θ))) (S.b*(1-θ)),
      χ y ∈ Ioo ℓ X ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (χ y) y = 0)

    (hRe : ∀ y ∈
        Icc (-S.b+(S.b*θ+η)/2)
            (S.b-(S.b*θ+η)/2),
      m ≤ (phaseDerivative
        S.a S.b S.u S.h S.R e
        (cartPoint (χ y) y)).re) :

    let D :=
      phaseDerivative S.a S.b S.u S.h S.R e

    let χ₁ := fun y : ℝ =>
      let w := cartPoint (χ y) y
      (D w).im/(D w).re

    let δ := min ℓ (1/2:ℝ)
    let C := ((X+7)*(3/δ))/m

    ∀ y ∈
        Icc (-S.b+(S.b*θ+η)/2)
            (S.b-(S.b*θ+η)/2),

      AnalyticAt ℝ χ y ∧
      HasDerivAt χ (χ₁ y) y ∧
      |χ₁ y| ≤ C := by

  intro D χ₁ δ C

  let F :=
    closedRightStripPhase
      S.a S.b S.u S.h S.R lam e

  let J :=
    Ioo (-(S.b*(1-θ))) (S.b*(1-θ))

  let U : Set ℂ :=
    {z | z.re ∈ Ioo ℓ X ∧ z.im ∈ J}

  have hu : 0 < S.u := by
    linarith [S.u_lower]

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hR1 : 1 ≤ S.R := by
    linarith [S.R_box.1]

  have hRS : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hLam := a18_lambda_eq S he

  have hbθ : 0 < S.b*θ :=
    mul_pos S.b_pos hθ

  have hJ (t : ℝ) (ht : t ∈ J) :
      t ∈ Icc (-S.b) S.b := by
    change
      t ∈ Ioo (-(S.b*(1-θ)))
        (S.b*(1-θ)) at ht
    constructor <;>
      linarith only [ht.1,ht.2,hbθ]

  have hU : IsOpen U :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)

  -- Literal signed holomorphic derivative
  -- throughout the positive rectangle.

  have hDA (z : ℂ) (hz : z ∈ U) :
      HasDerivAt F (D z) z := by

    have hx : S.a < z.re :=
      haℓ.trans_lt hz.1.1

    have hx₀ : 0 < z.re :=
      hℓ.trans hz.1.1

    exact c24_closed_phase_hasDerivAt
      hu S.h_pos hR
      S.a_eq S.b_eq hRS hLam
      hx (hJ _ hz.2)
      (Or.inl hx₀)

  have hDiff : DifferentiableOn ℂ F U :=
    fun z hz =>
      (hDA z hz).differentiableAt.
        differentiableWithinAt

  have hFA : AnalyticOnNhd ℂ F U :=
    hDiff.analyticOnNhd hU

  -- Uniform scalar constants from A18/A19.

  obtain ⟨ha,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hδ : 0 < δ :=
    lt_min hℓ (by norm_num)

  have hδu : δ ≤ S.u :=
    (min_le_right _ _).trans S.u_lower

  have hX7 : 0 < X+7 := by
    linarith only [hℓ,hℓX]

  intro y hy

  -- A29's whole CLOSED middle interval is
  -- strictly inside the open A18 rectangle.

  have hd :
      S.b*θ < (S.b*θ+η)/2 := by
    linarith only [hOverlap]

  have hyJ : y ∈ J := by

    change y ∈
      Ioo (-(S.b*(1-θ)))
        (S.b*(1-θ))

    constructor

    · calc
        -(S.b*(1-θ)) =
          -S.b+S.b*θ := by ring
        _ < -S.b+(S.b*θ+η)/2 := by
          linarith only [hd]
        _ ≤ y := hy.1

    · calc
        y ≤ S.b-(S.b*θ+η)/2 := hy.2
        _ < S.b-S.b*θ := by
          linarith only [hd]
        _ = _ := by ring

  let w := cartPoint (χ y) y

  have hχy := hχ y hyJ

  have hw : w ∈ U := by
    exact ⟨
      by simpa only [w,cartPoint_re]
        using hχy.1,
      by simpa only [w,cartPoint_im]
        using hyJ⟩

  have hF₀ : (F w).re = 0 :=
    hχy.2

  have hDre : m ≤ (D w).re :=
    hRe y hy

  have hDpos : 0 < (D w).re :=
    hm.trans_le hDre

  -- Local uniqueness of the same zero selector,
  -- not an assumption of continuity.

  have hUni :
      ∀ᶠ z in 𝓝 w,
        (F z).re = 0 →
          χ z.im = z.re := by

    filter_upwards [hU.mem_nhds hw]
      with z hz hzero

    have hZ :
        cartPoint z.re z.im = z := by
      apply Complex.ext <;> simp

    obtain ⟨x₀,_,hUnique₀⟩ :=
      hUnique z.im hz.2

    have h₁ :
        χ z.im = x₀ :=
      hUnique₀ _
        (hχ z.im hz.2)

    have h₂ : z.re = x₀ := by
      apply hUnique₀
      refine ⟨hz.1,?_⟩
      simpa only [boundaryRePhase,hZ,F]
        using hzero

    exact h₁.trans h₂.symm

  have hχA : AnalyticAt ℝ χ y := by

    simpa only [w,cartPoint_im] using
      analytic_real_zeroGraph_via_inverse
        (hFA w hw) (hDA w hw)
        hDpos hF₀ hUni

  -- Differentiate the literal zero identity.

  have hx :
      HasDerivAt χ (deriv χ y) y :=
    hχA.differentiableAt.hasDerivAt

  let γ := fun t : ℝ =>
    cartPoint (χ t) t

  have hΓ :
      HasDerivAt γ
        (((deriv χ y:ℝ):ℂ)+I) y :=
    graph_hasDerivAt hx

  have hFD :
      HasDerivAt F (D w) (γ y) :=
    hDA w hw

  have hChain := hFD.comp y hΓ

  have hReal :
      HasDerivAt
        (fun t => (F (γ t)).re)
        ((D w).re*deriv χ y-(D w).im)
        y := by

    have H :=
      Complex.reCLM.hasFDerivAt.
        comp_hasDerivAt y hChain

    simpa only [
      Function.comp_def,
      Complex.reCLM_apply,
      Complex.mul_re,
      Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,
      add_zero,zero_add,mul_one] using H

  have hEvent :
      (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 y]
        (fun t => (F (γ t)).re) := by

    filter_upwards
      [(isOpen_Ioo : IsOpen J).mem_nhds hyJ]
      with t ht

    exact (hχ t ht).2.symm

  have hZeroD :=
    (hReal.congr_of_eventuallyEq hEvent).unique
      (hasDerivAt_const y (0:ℝ))

  have hSlope :
      deriv χ y = (D w).im/(D w).re := by
    apply (eq_div_iff hDpos.ne').mpr
    rw [mul_comm]
    linarith only [hZeroD]

  have hχD :
      HasDerivAt χ (χ₁ y) y := by

    change
      HasDerivAt χ
        ((D w).im/(D w).re) y

    rw [← hSlope]
    exact hx

  -- Literal root bound at the graph point.

  have hx₀ : 0 < χ y :=
    hℓ.trans hχy.1.1

  have hxa : S.a ≤ χ y :=
    haℓ.trans hχy.1.1.le

  have hyB := hJ y hyJ

  have hTipHi :
      ‖w-cartPoint S.a S.b‖ ≤ X+7 := by

    have H :=
      c23_cart_distance
        S.a (χ y) y S.b

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonpos (sub_nonpos.mpr hyB.2)]
      at H

    change
      ‖cartPoint (χ y) y-cartPoint S.a S.b‖
        ≤ X+7

    linarith only [
      H,hχy.1.2,ha,neg_abs_le S.a,
      hyB.1,hb3]

  have hTipLo :
      ‖w-cartPoint S.a (-S.b)‖ ≤ X+7 := by

    have H :=
      c23_cart_distance
        S.a (χ y) y (-S.b)

    rw [abs_of_nonneg (sub_nonneg.mpr hxa),
      abs_of_nonneg (sub_nonneg.mpr hyB.1)]
      at H

    change
      ‖cartPoint (χ y) y-cartPoint S.a (-S.b)‖
        ≤ X+7

    linarith only [
      H,hχy.1.2,ha,neg_abs_le S.a,
      hyB.2,hb3]

  have hRoot :
      ‖closedStripRoot S.a S.b w‖ ≤ X+7 := by

    apply (sq_le_sq₀
      (norm_nonneg _) hX7.le).mp

    rw [c23_closed_root_norm,pow_two]

    exact mul_le_mul
      hTipHi hTipLo
      (norm_nonneg _) hX7.le

  -- Existing C26 cap on the literal M,
  -- with no graph Lipschitz assumption.

  have hwδ : δ ≤ w.re := by
    rw [show w.re = χ y
      by simp [w]]
    exact (min_le_left _ _).trans
      hχy.1.1.le

  have hM :
      ‖phaseM S.u S.h S.R e w‖ ≤ 3/δ :=
    c26_positive_multiplier_cap
      hδ hδu S.h_pos.le
      hR1 he he1 hwδ

  have hDB :
      ‖D w‖ ≤ (X+7)*(3/δ) := by

    change
      ‖closedStripRoot S.a S.b w *
        phaseM S.u S.h S.R e w‖ ≤ _

    rw [norm_mul]

    exact mul_le_mul hRoot hM
      (norm_nonneg _) hX7.le

  refine ⟨hχA,hχD,?_⟩

  exact a26_central_slope_bound
    hm hDre hDB

end
end Nuttall.DeficitII
