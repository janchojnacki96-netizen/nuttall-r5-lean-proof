import Nuttall.DeficitIIFirstModeSzego
import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitIPhysicalVerticalJumpBound
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Interval Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Fixed Szego exponent cap on both whole rays. -/
def firstModeVerticalSzegoCap
    (r B G L : ℝ) : ℝ :=
  max
    (G/2+(r+6)*(max B (2*G/r)*(L+1)/2))
    ((1+6/r)*(G*(L+1)/2))

/-- The actual outer model, with the same
    first-mode Szego fields as B11. -/
def firstModeOuterValueB16
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :=
  outerModel
    (szegoInfinity a b χ (deriv χ)
      (firstModeLog d))
    (curvedGamma a b χ w)
    (szegoFunction a b χ (deriv χ)
      (firstModeLog d) w)

/-- Explicit coordinates, for either outward
    direction on the two physical rays. -/
private theorem verticalRay_coords_B16
    (a b σ t : ℝ) :
    let w := exteriorPhaseRayPoint a b σ t
    w.re = a ∧ w.im = σ*(b+t) := by
  simp [exteriorPhaseRayPoint,
    Complex.mul_re,Complex.mul_im]

private theorem verticalRay_dist_B16
    (a b σ t y : ℝ) :
    ‖exteriorPhaseRayPoint a b σ t -
      cartPoint a y‖ =
        |σ*(b+t)-y| := by

  have H :
      exteriorPhaseRayPoint a b σ t -
        cartPoint a y =
          I*((σ*(b+t)-y:ℝ):ℂ) := by
    unfold exteriorPhaseRayPoint cartPoint
    push_cast <;> ring

  rw [H,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

/-- The two endpoint distances are exactly
    t and t+2b, in either order. -/
theorem firstModeVertical_tip_distances
    {a b σ t : ℝ}
    (hb : 0 < b)
    (ht : 0 < t)
    (hσ : σ = 1 ∨ σ = -1) :
    let w := exteriorPhaseRayPoint a b σ t
    (‖w-cartPoint a b‖ = t ∧
      ‖w-cartPoint a (-b)‖ = t+2*b) ∨
    (‖w-cartPoint a b‖ = t+2*b ∧
      ‖w-cartPoint a (-b)‖ = t) := by

  dsimp only

  rw [verticalRay_dist_B16,
    verticalRay_dist_B16]

  have hbt : 0 ≤ t+2*b := by linarith

  rcases hσ with h | h

  · left
    rw [h,one_mul]
    constructor
    · rw [show b+t-b=t by ring,
        abs_of_nonneg ht.le]
    · rw [show b+t-(-b)=t+2*b by ring,
        abs_of_nonneg hbt]

  · right
    rw [h,neg_one_mul]
    constructor
    · rw [show -(b+t)-b=-(t+2*b) by ring,
        abs_neg,abs_of_nonneg hbt]
    · rw [show -(b+t)-(-b) = -t by ring,
        abs_neg,abs_of_nonneg ht.le]

/-- The gap to the ENTIRE compact cut
    is at least the outward height t. -/
private theorem verticalRay_cut_gap_B16
    {a b σ t : ℝ} {χ : ℝ → ℝ}
    (ht : 0 < t)
    (hσ : σ = 1 ∨ σ = -1)
    {z : ℂ} (hz : z ∈ curvedCut b χ) :
    t ≤ ‖z-exteriorPhaseRayPoint a b σ t‖ := by

  have hy : z.im ∈ Icc (-b) b := hz.1

  have H := Complex.abs_im_le_norm
    (z-exteriorPhaseRayPoint a b σ t)

  rw [Complex.sub_im,
    (verticalRay_coords_B16 a b σ t).2] at H

  apply le_trans _ H

  rcases hσ with h | h

  · rw [h,one_mul]
    exact
      (show t ≤ -(z.im-(b+t)) by
        linarith only [hy.2]).trans
          (neg_le_abs _)

  · rw [h,neg_one_mul]
    exact
      (show t ≤ z.im-(-(b+t)) by
        linarith only [hy.1]).trans
          (le_abs_self _)

/-- Bound the literal Szego exponent on the
    two infinite physical rays.

    The tube radius r is FIXED, not rho. -/
theorem firstModeSzegoExponent_ray_bound
    {a b Xr L r B G d : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L r B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hb3 : b ≤ 3)
    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) :
    let w := exteriorPhaseRayPoint a b σ t
    ‖szegoExponent a b χ (deriv χ)
      (firstModeLog d) w‖ ≤
        firstModeVerticalSzegoCap r B G L := by

  intro w

  let K := curvedCut b χ
  let g := firstModeLog d
  let T := curvedRoot a b χ w

  have hb : 0 < b := HS.graph.height_pos
  have hr : 0 < r := HS.radius_pos
  have hG : 0 ≤ G := HS.value_nonneg

  have horder : -b ≤ b := by linarith

  have hOff : w ∉ K := by
    intro hw
    have H := verticalRay_cut_gap_B16 (a := a) ht hσ hw
    change t ≤ ‖w-w‖ at H
    have hbad : t ≤ (0 : ℝ) := by simpa using H
    exact (not_le_of_gt ht) hbad

  have hA : cartPoint a b ∈ K := by
    change
      (cartPoint a b).im ∈ Icc (-b) b ∧
        (cartPoint a b).re =
          χ (cartPoint a b).im
    rw [cartPoint_re,cartPoint_im,
      HS.graph.right_end]
    exact ⟨⟨horder,le_rfl⟩,rfl⟩

  have hB : cartPoint a (-b) ∈ K := by
    change
      (cartPoint a (-b)).im ∈ Icc (-b) b ∧
        (cartPoint a (-b)).re =
          χ (cartPoint a (-b)).im
    rw [cartPoint_re,cartPoint_im,
      HS.graph.left_end]
    exact ⟨⟨le_rfl,horder⟩,rfl⟩

  have hneA : w ≠ cartPoint a b :=
    fun H => hOff (H.symm ▸ hA)

  have hneB : w ≠ cartPoint a (-b) :=
    fun H => hOff (H.symm ▸ hB)

  have hdist :=
    firstModeVertical_tip_distances
      (a := a) hb ht hσ

  change
    (‖w-cartPoint a b‖=t ∧
      ‖w-cartPoint a (-b)‖=t+2*b) ∨
    (‖w-cartPoint a b‖=t+2*b ∧
      ‖w-cartPoint a (-b)‖=t) at hdist

  have hRootSq : ‖T‖^2=t*(t+2*b) := by
    unfold T
    rw [curvedRoot_norm_sq hneA hneB]
    rcases hdist with ⟨H₁,H₂⟩ |
      ⟨H₁,H₂⟩ <;> rw [H₁,H₂] <;> ring

  have hRoot : ‖T‖ ≤ t+2*b := by
    apply
      (sq_le_sq₀ (norm_nonneg _)
        (show 0 ≤ t+2*b by linarith)).mp
    rw [hRootSq,pow_two]
    exact mul_le_mul_of_nonneg_right
      (by linarith) (by linarith)

  by_cases hnear : t < r

  · have hwU :
        w ∈ physicalCutTube K r := by

      change infDist w K < r

      rcases hdist with ⟨H₁,_⟩ | ⟨_,H₂⟩

      · have H :=
          infDist_le_dist_of_mem hA (x := w)
        rw [dist_eq_norm,H₁] at H
        exact H.trans_lt hnear

      · have H :=
          infDist_le_dist_of_mem hB (x := w)
        rw [dist_eq_norm,H₂] at H
        exact H.trans_lt hnear

    have hRootNear : ‖T‖ ≤ r+6 := by
      linarith only [hRoot,hnear,hb3]

    have hMax : 0 ≤ max B (2*G/r) :=
      (div_nonneg
        (mul_nonneg (by norm_num) hG)
        hr.le).trans (le_max_right _ _)

    have hCoef :
        0 ≤ max B (2*G/r)*(L+1)/2 :=
      by positivity

    calc
      _ ≤ G/2+‖T‖*(max B (2*G/r)*(L+1)/2) :=
        HS.szegoExponent_norm_le hwU hOff

      _ ≤ G/2+(r+6)*(max B (2*G/r)*(L+1)/2) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_right
            hRootNear hCoef) _

      _ ≤ _ := le_max_left _ _

  · have hfar : r ≤ t :=
      le_of_not_gt hnear

    let A : ℝ := G*(L+1)/t
    let J := Ioo (-b) b
    let μ : Measure ℝ := volume.restrict J

    let f (y : ℝ) :=
      g (cartPoint (χ y) y) *
        curvedPlusDensity a b χ (deriv χ) w y

    have hMajor :
        Integrable
          (fun y => A*arcsineWeight b y) μ := by

      exact
        (intervalIntegrable_iff_integrableOn_Ioo_of_le
          horder (by finiteness)
          (by finiteness)).mp
            ((arcsineWeight_integrable hb).const_mul A)

    have hPoint :
        ∀ᵐ y ∂μ, ‖f y‖ ≤ A*arcsineWeight b y := by

      filter_upwards
        [ae_restrict_mem
          (μ := volume) (s := J) measurableSet_Ioo]
        with y hy

      have hy' : y ∈ Ioo (-b) b := hy

      let s := cartPoint (χ y) y

      have hs : s ∈ K := by
        change
          s.im ∈ Icc (-b) b ∧
            s.re=χ s.im
        simp only [s,cartPoint_re,cartPoint_im]
        exact ⟨Ioo_subset_Icc_self hy',True.intro⟩

      have hgap : t ≤ ‖s-w‖ :=
        verticalRay_cut_gap_B16 (a := a) ht hσ hs

      have hg : ‖g s‖ ≤ G :=
        HS.value_bound _ (HS.cut_subset hs)

      have hNum :=
        curvedCauchyNumerator_arcsine_bound
          hb hy' (HS.graph.graph_value y hy').1
          (HS.graph.graph_deriv_bound y hy')

      have he :
          f y =
            (g s *
              curvedCauchyNumerator
                a b χ (deriv χ) y)/(s-w) := by

        unfold f curvedPlusDensity
          curvedCauchyNumerator s
        simp only [mul_inv_rev,div_eq_mul_inv]
        ring

      rw [he,norm_div,norm_mul]

      calc
        _ ≤
            (‖g s‖ *
              ‖curvedCauchyNumerator
                a b χ (deriv χ) y‖)/t :=
          div_le_div_of_nonneg_left
            (by positivity) ht hgap

        _ ≤
            (G*((L+1)*arcsineWeight b y))/t :=
          div_le_div_of_nonneg_right
            (mul_le_mul hg hNum
              (norm_nonneg _) hG)
            ht.le

        _ = _ := by unfold A; ring

    have hInt :
        ‖∫ y in (-b)..b,f y‖ ≤ A*Real.pi := by

      rw [intervalIntegral.integral_of_le horder,
        integral_Ioc_eq_integral_Ioo]

      calc
        _ ≤ ∫ y, A*arcsineWeight b y ∂μ :=
          MeasureTheory.norm_integral_le_of_norm_le
            hMajor hPoint

        _ = _ := by
          change
            (∫ y in Ioo (-b) b,
              A*arcsineWeight b y) = _
          rw [←integral_Ioc_eq_integral_Ioo,
            ←intervalIntegral.integral_of_le horder,
            intervalIntegral.integral_const_mul,
            arcsineWeight_intervalIntegral hb]

    have hden :
        ‖(2:ℂ)*(Real.pi:ℂ)*I‖ =
          2*Real.pi := by
      simp [Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]

    have hRatio : 2*b/t ≤ 6/r := by

      calc
        _ ≤ 6/t :=
          div_le_div_of_nonneg_right
            (by linarith) ht.le

        _ ≤ _ :=
          div_le_div_of_nonneg_left
            (by norm_num) hr hfar

    change
      ‖T*((∫ y in (-b)..b,f y)/
        (2*(Real.pi:ℂ)*I))‖ ≤ _

    rw [norm_mul,norm_div,hden]

    calc
      _ ≤ ‖T‖*((A*Real.pi)/(2*Real.pi)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hInt
            (by positivity))
          (norm_nonneg _)

      _ = ‖T‖*(G*(L+1)/(2*t)) := by
        unfold A
        field_simp [Real.pi_ne_zero,ht.ne'] <;> ring

      _ ≤ (t+2*b)*(G*(L+1)/(2*t)) :=
        mul_le_mul_of_nonneg_right hRoot
          (by positivity)

      _ = (1+2*b/t)*(G*(L+1)/2) := by
        field_simp [ht.ne'] <;> ring

      _ ≤ (1+6/r)*(G*(L+1)/2) :=
        mul_le_mul_of_nonneg_right
          (add_le_add_right hRatio 1)
          (by positivity)

      _ ≤ _ := le_max_right _ _

/-- Uniform D and D^{-1} bounds on both rays. -/
theorem firstModeSzego_ray_norms
    {a b Xr L r B G d : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L r B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hb3 : b ≤ 3)
    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) :
    let w := exteriorPhaseRayPoint a b σ t
    let D := szegoFunction a b χ (deriv χ)
      (firstModeLog d) w
    let C := Real.exp
      (firstModeVerticalSzegoCap r B G L)
    ‖D‖ ≤ C ∧ ‖D⁻¹‖ ≤ C := by

  simpa only [szegoFunction] using
    norm_exp_and_inverse_le
      (firstModeSzegoExponent_ray_bound
        HS hL hb3 hσ ht)

/-- Actual model constant, independent of rho. -/
def firstModeVerticalModelConstant
    (r B G L : ℝ) : ℝ :=
  12*(
    Real.exp (szegoInfinityExponentCap G L) *
    Real.exp (firstModeVerticalSzegoCap r B G L)
    )^2

/-- Derive the product of the norms of the
    actual outer model and its inverse.

    The quarter-root contributes rho^{-1/2}
    to the PRODUCT, not to each factor. -/
theorem firstModeOuter_product_ray
    {a b Xr L r B G d ρ : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L r B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hb3 : b ≤ 3)
    (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)
    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : ρ ≤ t) :
    let w := exteriorPhaseRayPoint a b σ t
    ‖firstModeOuterValueB16 a b d χ w‖ *
      ‖firstModeOuterModelInv a b d χ w‖ ≤
        firstModeVerticalModelConstant r B G L /
          Real.sqrt ρ := by

  intro w

  have hb : 0 < b := HS.graph.height_pos
  have ht0 : 0 < t := hρ.trans_le ht

  let I₀ := Real.exp (szegoInfinityExponentCap G L)
  let D₀ := Real.exp (firstModeVerticalSzegoCap r B G L)
  let Q := quarterLensBound 1 (t+2*b) t

  have hR : 0 < t+2*b := by linarith

  have hdist :=
    firstModeVertical_tip_distances
      (a := a) hb ht0 hσ

  change
    (‖w-cartPoint a b‖=t ∧
      ‖w-cartPoint a (-b)‖=t+2*b) ∨
    (‖w-cartPoint a b‖=t+2*b ∧
      ‖w-cartPoint a (-b)‖=t) at hdist

  have hBounds :
      t ≤ ‖w-cartPoint a b‖ ∧
      t ≤ ‖w-cartPoint a (-b)‖ ∧
      ‖w-cartPoint a b‖ ≤ t+2*b ∧
      ‖w-cartPoint a (-b)‖ ≤ t+2*b := by

    rcases hdist with ⟨H₁,H₂⟩ |
      ⟨H₁,H₂⟩ <;>
      rw [H₁,H₂] <;>
      exact ⟨by linarith,by linarith,
        by linarith,by linarith⟩

  obtain ⟨hg,hgi⟩ :=
    curvedGamma_and_inv_le_of_tip_distances
      (χ := χ) (m := 1)
      (by norm_num) hR ht0
      (by simpa only [one_mul] using hBounds.1)
      (by simpa only [one_mul] using hBounds.2.1)
      hBounds.2.2.1 hBounds.2.2.2

  obtain ⟨hi,hii⟩ :=
    szegoInfinity_norm_and_inv_norm_le_of_local_data
      HS

  obtain ⟨hD,hDi⟩ :=
    firstModeSzego_ray_norms HS hL hb3 hσ ht0

  have hRatio :
      (t+2*b)/t ≤ 9/ρ := by

    apply (div_le_div_iff₀ ht0 hρ).2

    have H₁ :=
      mul_le_mul_of_nonneg_right
        hρ₁ ht0.le

    have H₂ :=
      mul_le_mul_of_nonneg_right
        (show 2*b ≤ 6 by linarith)
        hρ.le

    have H₃ :=
      mul_le_mul_of_nonneg_left ht
        (by norm_num : (0:ℝ) ≤ 6)

    nlinarith only [H₁,H₂,H₃,ht0.le]

  have hQsq : Q^2 ≤ 3/Real.sqrt ρ := by

    unfold Q quarterLensBound

    rw [Real.sq_sqrt (Real.sqrt_nonneg _),
      div_one]

    calc
      _ ≤ Real.sqrt (9/ρ) :=
        Real.sqrt_le_sqrt hRatio

      _ = _ := by
        rw [Real.sqrt_div
          (by norm_num : (0:ℝ) ≤ 9)]
        norm_num

  obtain ⟨hN,hNi⟩ :=
    outerModel_norms_le hi hii hD hDi hg hgi

  change
    ‖firstModeOuterValueB16 a b d χ w‖ ≤
      2*I₀*D₀*Q at hN

  change
    ‖firstModeOuterModelInv a b d χ w‖ ≤
      2*I₀*D₀*Q at hNi

  calc
    _ ≤ (2*I₀*D₀*Q)*(2*I₀*D₀*Q) :=
      mul_le_mul hN hNi
        (norm_nonneg _)
        ((norm_nonneg _).trans hN)

    _ = 4*(I₀*D₀)^2*Q^2 := by ring

    _ ≤ 4*(I₀*D₀)^2*(3/Real.sqrt ρ) :=
      mul_le_mul_of_nonneg_left
        hQsq (by positivity)

    _ = _ := by
      unfold firstModeVerticalModelConstant I₀ D₀
      ring

end
end Nuttall.DeficitII
