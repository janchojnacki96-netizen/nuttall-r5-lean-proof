import Nuttall.DeficitIISaddleLiteralPhaseMatch
import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIRightStripBoundary
import Nuttall.DeficitIICorrectionContour
import Nuttall.DeficitIISaddleGaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

/-- Exact factorization at the two original tips. -/
theorem c23_radicand_factor
    (a b : ℝ) (w : ℂ) :
    radicand a b w =
      (w-cartPoint a b)*(w-cartPoint a (-b)) := by
  unfold radicand cartPoint
  push_cast
  linear_combination
    ((b : ℂ)^2)*Complex.I_sq

/-- The closed strip root has the expected
endpoint size, including at the boundary. -/
theorem c23_closed_root_norm
    (a b : ℝ) (w : ℂ) :
    ‖closedStripRoot a b w‖^2 =
      ‖w-cartPoint a b‖ *
        ‖w-cartPoint a (-b)‖ := by
  rw [← norm_pow,closedStripRoot_sq,
    c23_radicand_factor,norm_mul]

theorem c23_closed_root_positive
    {a b : ℝ} {w : ℂ}
    (hx : a < w.re)
    (hy : w.im ∈ Icc (-b) b) :
    0 < (closedStripRoot a b w).re := by

  have hr :
      0 < (radicand a b w).re := by

    have H :
        0 ≤ (b-w.im)*(b+w.im) :=
      mul_nonneg
        (sub_nonneg.mpr hy.2)
        (by linarith only [hy.1])

    have H' :
        0 < (w.re-a)^2 :=
      pow_pos (sub_pos.mpr hx) 2

    simp [radicand,pow_two,Complex.mul_re,
      Complex.mul_im]

    nlinarith only [H,H']

  simpa [closedStripRoot,c12Half]
    using c12_half_re_pos (radicand a b w) hr

/-- The actual moved-cut root agrees with the
positive strip root strictly to the right of
the SAME physical graph.

No nonnegativity assumption on a. -/
theorem c23_right_root
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hy : w.im ∈ Icc (-b) b)
    (hχ : a ≤ χ w.im)
    (hx : χ w.im < w.re) :
    curvedRoot a b χ w =
      closedStripRoot a b w := by

  have hxa : a < w.re :=
    hχ.trans_lt hx

  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.re H
    rw [cartPoint_re] at H'
    linarith only [hxa,H']

  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.re H
    rw [cartPoint_re] at H'
    linarith only [hxa,H']

  have hJ : w ∉ oldSlit a b :=
    fun H => (ne_of_gt hxa) H.1

  have hU : w ∉ betweenCuts a b χ :=
    fun H => (not_lt_of_ge hx.le) H.2.2

  let Z := cutRatio a b w
  let Q := curvedGamma a b χ w ^ 2

  have hZi : Z.im < 0 := by
    unfold Z
    rw [cutRatio_im]

    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg
        (by positivity)
        (sub_neg.mpr hxa))
      (Complex.normSq_pos.mpr
        (sub_ne_zero.mpr hB))

  have hQsq : Q^2 = Z := by
    dsimp [Q,Z]
    rw [← pow_mul]
    exact curvedGamma_fourth hA hB

  have hQexp :
      Q = Complex.exp (Complex.log Z/2) := by

    unfold Q Z

    rw [gamma_outside_cuts hb hJ hU]

    unfold principalQuarter

    rw [← Complex.exp_nat_mul]

    congr 1
    push_cast <;> ring

  have hQr : 0 < Q.re := by

    rw [hQexp,Complex.exp_re]

    apply mul_pos (Real.exp_pos _)

    apply Real.cos_pos_of_mem_Ioo

    have harg : Z.arg < 0 :=
      Complex.arg_neg_iff.mpr hZi

    have harg' := Complex.neg_pi_lt_arg Z

    rw [show (2 : ℂ) =
      ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_im,Complex.log_im]

    exact ⟨by linarith only [harg'],
      by linarith [Real.pi_pos,harg]⟩

  have hQi : Q.im ≤ 0 := by

    have H := congrArg Complex.im hQsq

    simp [pow_two,Complex.mul_im] at H

    by_contra! h

    nlinarith only [
      H,hZi,mul_pos hQr h]

  have hTr : 0 < (curvedRoot a b χ w).re := by

    change
      0 < ((w-cartPoint a (-b))*Q).re

    simp only [
      Complex.mul_re,Complex.sub_re,
      Complex.sub_im,cartPoint_re,
      cartPoint_im]

    have H₁ :=
      mul_pos (sub_pos.mpr hxa) hQr

    have H₂ :=
      mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hy.1) hQi

    linarith only [H₁,H₂]

  apply c12_positive_square_unique
    _ _ hTr
    (c23_closed_root_positive hxa hy)

  rw [curvedRoot_square hA hB,
    closedStripRoot_sq,c23_radicand_factor]

/-- Elementary distance estimate for a horizontal
point and either actual endpoint. -/
theorem c23_cart_distance
    (a x y z : ℝ) :
    ‖cartPoint x y-cartPoint a z‖ ≤
      |x-a|+|y-z| := by

  have he :
      cartPoint x y-cartPoint a z =
        ((x-a : ℝ) : ℂ)+
          I*((y-z : ℝ) : ℂ) := by
    unfold cartPoint
    push_cast
    ring

  rw [he]

  calc
    _ ≤ ‖((x-a : ℝ) : ℂ)‖+
        ‖I*((y-z : ℝ) : ℂ)‖ :=
      norm_add_le _ _
    _ = _ := by
      simp only [norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The clipped contour remains on the correct
side of the graph; its horizontal displacement
is explicitly controlled. -/
theorem c23_middle_geometry
    (a b xstar e D m y : ℝ)
    (χ : ℝ → ℝ)
    (he : 0 < e)
    (hm : 0 < m)
    (hχ : a ≤ χ y)
    (hmove : xstar-a ≤ D*e^3)
    (hdepth : m*(b-|y|) ≤ χ y-a)
    (hy : y ∈ Icc (-b) b) :

    let x := correctionX b xstar e χ y

    χ y < x ∧
    xstar ≤ x ∧

    ((x = χ y+e^6) ∨

      (x = xstar ∧
        x-χ y ≤ D*e^3 ∧
        b-|y| ≤ (D/m)*e^3)) := by

  intro x

  have hx :
      x = max xstar (χ y+e^6) := by
    unfold x correctionX
    rw [correctionHeight_eq hy]

  have hgap : 0 < e^6 :=
    pow_pos he 6

  have hright : χ y < x := by
    rw [hx]
    exact
      (lt_add_of_pos_right _ hgap).trans_le
        (le_max_right _ _)

  have hstar : xstar ≤ x := by
    rw [hx]
    exact le_max_left _ _

  refine ⟨hright,hstar,?_⟩

  by_cases H : xstar ≤ χ y+e^6

  · left
    rw [hx,max_eq_right H]

  · right

    have hclip :
        χ y+e^6 ≤ xstar :=
      le_of_not_ge H

    have hxe : x = xstar := by
      rw [hx,max_eq_left hclip]

    have hdep :
        m*(b-|y|) ≤ D*e^3 := by
      linarith only [
        hdepth,hclip,hmove,hgap]

    refine ⟨hxe,?_,?_⟩

    · rw [hxe]
      linarith only [hχ,hmove]

    · calc
        b - |y| ≤ (D * e^3) / m :=
          (le_div_iff₀ hm).mpr
            (by
              calc
                (b - |y|) * m =
                  m * (b - |y|) := by ring
                _ ≤ _ := hdep)
        _ = (D / m) * e^3 := by ring

/-- One of the two endpoints is close whenever
the maximum selects the correction vertical. -/
theorem c23_clipped_tip_distance
    (a b xstar e D m x y : ℝ)
    (hm : 0 < m)
    (hy : y ∈ Icc (-b) b)
    (hx : a ≤ x)
    (hx' : x ≤ xstar)
    (hmove : xstar-a ≤ D*e^3)
    (hdepth : b-|y| ≤ (D/m)*e^3) :

    ‖cartPoint x y-cartPoint a b‖ ≤
        D*(1+1/m)*e^3 ∨

    ‖cartPoint x y-cartPoint a (-b)‖ ≤
        D*(1+1/m)*e^3 := by

  have hdist : x-a ≤ D*e^3 := by
    linarith only [hx',hmove]

  have hcoef :
      D*e^3+(D/m)*e^3 =
        D*(1+1/m)*e^3 := by ring

  by_cases h : 0 ≤ y

  · left

    have H := c23_cart_distance a x y b

    rw [abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr hy.2)]
      at H

    rw [abs_of_nonneg h] at hdepth

    linarith only [H,hdist,hdepth,hcoef]

  · right

    have H := c23_cart_distance a x y (-b)

    rw [abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg
        (sub_nonneg.mpr hy.1)] at H

    rw [abs_of_nonpos (le_of_not_ge h)]
      at hdepth

    linarith only [H,hdist,hdepth,hcoef]

/-- The square-root factor contributes epsilon^(3/2)
on the clipped part of the central contour. -/
theorem c23_clipped_root_cap
    (a b e D m L K : ℝ)
    (w : ℂ)
    (he : 0 < e)
    (hm : 0 < m)
    (hL : 0 ≤ L)
    (hK : 0 < K)

    (hbudget :
      L*(D*(1+1/m)) ≤ K^2)

    (hA : ‖w-cartPoint a b‖ ≤ L)
    (hB : ‖w-cartPoint a (-b)‖ ≤ L)

    (hnear :
      ‖w-cartPoint a b‖ ≤
          D*(1+1/m)*e^3 ∨
      ‖w-cartPoint a (-b)‖ ≤
          D*(1+1/m)*e^3) :

    ‖closedStripRoot a b w‖ ≤
      K*e*Real.sqrt e := by

  have hsq :
      ‖closedStripRoot a b w‖^2 ≤
        K^2*e^3 := by

    rw [c23_closed_root_norm]

    have H :
        (D*(1+1/m)*e^3)*L ≤
          K^2*e^3 := by

      calc
        _ = (L*(D*(1+1/m)))*e^3 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            hbudget (by positivity)

    rcases hnear with h | h

    · have hN : 0 ≤ D * (1 + 1/m) * e^3 :=
        (norm_nonneg (w - cartPoint a b)).trans h

      exact
        (mul_le_mul h hB
          (norm_nonneg _) hN).trans H

    · rw [mul_comm]

      have hN : 0 ≤ D * (1 + 1/m) * e^3 :=
        (norm_nonneg (w - cartPoint a (-b))).trans h

      exact
        (mul_le_mul h hA
          (norm_nonneg _) hN).trans H

  apply (sq_le_sq₀
    (norm_nonneg _) (by positivity)).mp

  calc
    _ ≤ K^2*e^3 := hsq
    _ = (K*e*Real.sqrt e)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt he.le]
      ring

/-- Horizontal FTC for the real boundary phase.

Continuity is used at the graph itself, not
differentiation of the moved root at its tip. -/
theorem c23_horizontal_upper
    (f f₁ : ℝ → ℝ)
    (l r C : ℝ)
    (hlr : l ≤ r)
    (hzero : f l = 0)
    (hc : ContinuousOn f (Icc l r))
    (hd : ∀ x ∈ Ioo l r,
      HasDerivAt f (f₁ x) x)
    (hcap : ∀ x ∈ Ioo l r, f₁ x ≤ C) :
    f r ≤ C*(r-l) := by

  have hdiff :
      DifferentiableOn ℝ f
        (interior (Icc l r)) := by

    intro x hx

    rw [interior_Icc] at hx

    exact (hd x hx).differentiableAt.differentiableWithinAt

  have hder :
      ∀ x ∈ interior (Icc l r),
        deriv f x ≤ C := by

    intro x hx

    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]

    exact hcap x hx

  have H :=
    Convex.image_sub_le_mul_sub_of_deriv_le
      (convex_Icc l r)
      hc hdiff hder
      l ⟨le_rfl, hlr⟩
      r ⟨hlr, le_rfl⟩ hlr

  rwa [hzero, sub_zero] at H

/-- Central contour estimate.

All guards refer to the SAME physical graph.
Neither the central phase decay nor the
remote-mass bound is assumed. -/
theorem c23_central_decay
    (a b u h R lam e xstar B c D m L K M : ℝ)
    (χ : ℝ → ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hb : 0 < b)
    (hB : 0 < B)
    (hBeq : B = 2*Real.log 2)
    (hc : 0 < c)
    (hm : 0 < m)
    (hD : 0 ≤ D)
    (hL : 0 ≤ L)
    (hK : 0 < K)
    (hM : 0 ≤ M)

    (hxstar : c*e^3 ≤ xstar)
    (hmove : xstar-a ≤ D*e^3)

    (hrootBudget :
      L*(D*(1+1/m)) ≤ K^2)

    (hsmallShift :
      M*L*e^2 ≤ B*c/2)

    (hsmallClip :
      M*K*D*Real.sqrt e ≤ B*c/2) :

    let X := correctionX b xstar e χ
    let P := boundaryRePhase a b u h R lam e
    let φ := c18LiteralPhi a b u h R lam e χ

    -- The literal signed zero-level graph.
    (∀ y ∈ Icc (-b) b,
      a ≤ χ y ∧
      P (χ y) y = 0 ∧
      m*(b-|y|) ≤ χ y-a) →

    -- Exact one-sided horizontal phase jet.
    (∀ y ∈ Icc (-b) b,
      ContinuousOn
        (fun x => P x y)
        (Icc (χ y) (X y)) ∧
      ∀ x ∈ Ioo (χ y) (X y),
        HasDerivAt (fun r => P r y)
          ((closedStripRoot a b (cartPoint x y)) *
            phaseM u h R e (cartPoint x y)).re x) →

    -- Uniform physical multiplier and
    -- endpoint-distance caps on those segments.
    (∀ y ∈ Icc (-b) b,
      ∀ x ∈ Ioo (χ y) (X y),
        ‖phaseM u h R e (cartPoint x y)‖ ≤ M ∧
        ‖cartPoint x y-cartPoint a b‖ ≤ L ∧
        ‖cartPoint x y-cartPoint a (-b)‖ ≤ L) →

    -- Real-part calibration on the strictly
    -- shifted right bank, with the C18 level.
    (∀ y ∈ Icc (-b) b,
      (φ (cartPoint (X y) y)).re =
        P (X y) y) →

    ∀ y ∈ Icc (-b) b,

      (c13Action e φ
        (correctionPoint b xstar e χ y)).re ≤
          -(B*c/2)*e^4 := by

  intro X P φ hGraph hJet hCaps hCal y hy

  obtain ⟨hχ,hzero,hdepth⟩ :=
    hGraph y hy

  obtain ⟨hcont,hder⟩ :=
    hJet y hy

  obtain ⟨hright,hstar,hcases⟩ :=
    c23_middle_geometry
      a b xstar e D m y χ
      he hm hχ hmove hdepth hy

  have hright' : χ y < X y := hright
  have hstar' : xstar ≤ X y := hstar

  have hFTC (C : ℝ)
      (hbound : ∀ x ∈ Ioo (χ y) (X y),
        (closedStripRoot a b (cartPoint x y) *
          phaseM u h R e (cartPoint x y)).re ≤ C) :
      P (X y) y ≤ C*(X y-χ y) :=
    c23_horizontal_upper
      (fun x => P x y)
      (fun x =>
        (closedStripRoot a b (cartPoint x y) *
          phaseM u h R e (cartPoint x y)).re)
      (χ y) (X y) C
      hright'.le hzero hcont hder hbound

  have hPhase :
      P (X y) y ≤ (B*c/2)*e^4 := by

    rcases hcases with hshift | hclip

    · have hbound
          (x : ℝ)
          (hx : x ∈ Ioo (χ y) (X y)) :
          (closedStripRoot a b (cartPoint x y) *
            phaseM u h R e (cartPoint x y)).re ≤
              M*L := by

        obtain ⟨hMp,hA,hB'⟩ :=
          hCaps y hy x hx

        have hroot :
            ‖closedStripRoot a b
              (cartPoint x y)‖ ≤ L := by

          apply (sq_le_sq₀
            (norm_nonneg _) hL).mp

          rw [c23_closed_root_norm,pow_two]

          exact mul_le_mul hA hB'
            (norm_nonneg _) hL

        calc
          _ ≤ ‖closedStripRoot a b (cartPoint x y) *
              phaseM u h R e (cartPoint x y)‖ :=
            Complex.re_le_norm _
          _ ≤ L*M := by
            rw [norm_mul]
            exact mul_le_mul hroot hMp
              (norm_nonneg _) hL
          _ = _ := by ring

      change X y = χ y + e^6 at hshift

      calc
        P (X y) y ≤ M * L * (X y - χ y) :=
          hFTC (M * L) hbound

        _ = (M * L * e^2) * e^4 := by
          rw [hshift]
          ring

        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            hsmallShift (by positivity)

    · obtain ⟨hxe,hlen,htip⟩ := hclip

      change X y = xstar at hxe

      change X y-χ y ≤ D*e^3 at hlen

      have hbound
          (x : ℝ)
          (hx : x ∈ Ioo (χ y) (X y)) :
          (closedStripRoot a b (cartPoint x y) *
            phaseM u h R e (cartPoint x y)).re ≤
              M*K*e*Real.sqrt e := by

        obtain ⟨hMp,hA,hB'⟩ :=
          hCaps y hy x hx

        have hxa : a ≤ x :=
          hχ.trans hx.1.le

        have hxx : x ≤ xstar := by
          rw [← hxe]
          exact hx.2.le

        have hnear :=
          c23_clipped_tip_distance
            a b xstar e D m x y
            hm hy hxa hxx hmove htip

        have hroot :=
          c23_clipped_root_cap
            a b e D m L K (cartPoint x y)
            he hm hL hK hrootBudget
            hA hB' hnear

        calc
          _ ≤ ‖closedStripRoot a b (cartPoint x y) *
              phaseM u h R e (cartPoint x y)‖ :=
            Complex.re_le_norm _
          _ ≤ (K*e*Real.sqrt e)*M := by
            rw [norm_mul]
            exact mul_le_mul hroot hMp
              (norm_nonneg _) (by positivity)
          _ = _ := by ring

      calc
        _ ≤ (M*K*e*Real.sqrt e)*(X y-χ y) :=
          hFTC _ hbound
        _ ≤ (M*K*e*Real.sqrt e)*(D*e^3) :=
          mul_le_mul_of_nonneg_left hlen
            (by positivity)
        _ = (M*K*D*Real.sqrt e)*e^4 := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            hsmallClip (by positivity)

  -- The actual second theta mode supplies
  -- a uniform negative quartic term.

  have hxlow : c*e^3 ≤ X y :=
    hxstar.trans hstar'

  have hpen :=
    mul_le_mul_of_nonneg_left
      hxlow
      (mul_nonneg hB.le he.le)

  change
    (c13Action e φ (cartPoint (X y) y)).re ≤ _

  unfold c13Action

  rw [← hBeq]

  simp only [
    Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,
    cartPoint_re,zero_mul,sub_zero]

  rw [hCal y hy]

  nlinarith only [hPhase,hpen]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c23_radicand_factor
#print axioms Nuttall.DeficitII.c23_closed_root_norm
#print axioms Nuttall.DeficitII.c23_closed_root_positive
#print axioms Nuttall.DeficitII.c23_right_root
#print axioms Nuttall.DeficitII.c23_middle_geometry
#print axioms Nuttall.DeficitII.c23_clipped_tip_distance
#print axioms Nuttall.DeficitII.c23_clipped_root_cap
#print axioms Nuttall.DeficitII.c23_horizontal_upper
#print axioms Nuttall.DeficitII.c23_central_decay
