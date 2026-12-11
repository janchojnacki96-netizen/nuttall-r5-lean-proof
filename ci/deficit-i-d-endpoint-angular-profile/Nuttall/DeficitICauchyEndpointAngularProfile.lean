import Nuttall.DeficitILensTransitionArgAnchor
import Nuttall.DeficitIEndpointTwoLipAngularRegions
import Nuttall.DeficitICauchyNativeCentralMiddlePaneH

/-! The actual endpoint profile specializes to the straight collar
and the horizontal model at the two ends of the turn. The open
horizontal bank selector is proved in the *same* model chart and
applies to the same literal exterior row. No assertion is made
about chart overlap or labels on the negative axis. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
set_option autoImplicit false

theorem lensTurnAngleAtSq_collar_core
    {ρ c₁ C₁ r : ℝ} (hd : 0 < C₁*ρ) (hr₀ : 0 ≤ r) (hr : r ≤ C₁*ρ) :
    lensTurnAngleAtSq ρ c₁ C₁ (r^2) = 2*Real.pi/3 := by
  unfold lensTurnAngleAtSq lensAlpha
  rw [Real.sqrt_sq hr₀,(lensCutoff_left ρ C₁ r hd hr).1,lensBlend_zero]
  ring

theorem lensTurnAngleAtSq_horizontal_end
    {ρ c₁ C₁ r : ℝ} (hd : 0 < C₁*ρ) (hr : 2*(C₁*ρ) ≤ r) :
    lensTurnAngleAtSq ρ c₁ C₁ (r^2) = Real.pi-Real.arcsin (c₁*ρ/r) := by
  have hr₀ : 0 ≤ r := by linarith only [hd,hr]
  unfold lensTurnAngleAtSq lensAlpha
  rw [Real.sqrt_sq hr₀,(lensCutoff_right ρ C₁ r hd hr).1,lensBlend_one]

private theorem endpointProfile_horizontal_radius
    {ρ c₁ C₁ r : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (hr : 2*(C₁*ρ) ≤ r) :
    0 < C₁*ρ ∧ c₁*ρ < r := by
  have hC : 0 < C₁ := by linarith only [hc,hSmall]
  have hd : 0 < C₁*ρ := mul_pos hC hρ
  have h1 : c₁ < C₁ := by linarith only [hc,hSmall]
  have hm : c₁*ρ < C₁*ρ := mul_lt_mul_of_pos_right h1 hρ
  exact ⟨hd,hm.trans_le (show C₁*ρ ≤ r by linarith only [hd,hr])⟩

/-- The extended profile meets precisely the existing horizontal
model curve on each bank, not an equal-angle substitute curve. -/
theorem lensTurnAngleAtSq_horizontal_polar_point
    {ρ c₁ C₁ r : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (hr : 2*(C₁*ρ) ≤ r) (upper : Bool) :
    lensPoint r upper (Real.pi-lensTurnAngleAtSq ρ c₁ C₁ (r^2)) =
      lensHorizontal (c₁*ρ) upper r := by
  obtain ⟨hd,hm⟩ := endpointProfile_horizontal_radius hρ hc hSmall hr
  rw [lensTurnAngleAtSq_horizontal_end hd hr,sub_sub_cancel]
  exact lensBeta_polar_eq_horizontal _ _ upper (mul_nonneg hc.le hρ.le) hm

theorem endpointTwoLipAngularRegion_profile_collar
    {ρ c₁ C₁ : ℝ} (hd : 0 < C₁*ρ) (tipUpper : Bool) {z : ℂ}
    (hz : ‖z‖ ≤ C₁*ρ) :
    endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁) z =
      endpointTwoLipAngularRegion tipUpper (fun _ => 2*Real.pi/3) z := by
  unfold endpointTwoLipAngularRegion
  rw [lensTurnAngleAtSq_collar_core hd (norm_nonneg z) hz]

/-- In the left half of the model chart, the interior of a bank is
strictly between its horizontal lip and the negative axis. The axis
is excluded in the bridge below, not assigned an analytic branch. -/
def endpointHorizontalStripRegion (tipUpper : Bool) (m : ℝ) (z : ℂ) : Option Bool :=
  if 0 < z.im ∧ z.im < m then some tipUpper
  else if -m < z.im ∧ z.im < 0 then some (!tipUpper)
  else none

private theorem endpoint_asin_div_lt_iff
    {x m r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hm : m ≤ r) :
    Real.arcsin (x/r) < Real.arcsin (m/r) ↔ x < m := by
  constructor
  · intro h
    by_contra! h'
    have hle : m/r ≤ x/r := div_le_div_of_nonneg_right h' hr.le
    exact (not_le_of_gt h) (Real.monotone_arcsin hle)
  · intro h
    have hx₁ : -1 ≤ x/r := (by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hx hr.le)
    have hm₁ : m/r ≤ 1 := (div_le_one hr).2 hm
    exact Real.arcsin_lt_arcsin hx₁ ((div_lt_div_iff_of_pos_right hr).2 h) hm₁

theorem endpointTwoLipAngularRegion_profile_horizontal
    {ρ c₁ C₁ : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁)
    (tipUpper : Bool) {z : ℂ}
    (hr : 2*(C₁*ρ) ≤ ‖z‖) (hre : z.re < 0) (hoff : z.im ≠ 0) :
    endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁) z =
      endpointHorizontalStripRegion tipUpper (c₁*ρ) z := by
  obtain ⟨hd,hm⟩ := endpointProfile_horizontal_radius hρ hc hSmall hr
  have hnorm : 0 < ‖z‖ := (mul_pos hc hρ).trans hm
  let A := Real.pi-Real.arcsin (c₁*ρ/‖z‖)
  have hA : 0 < A := by
    dsimp only [A]
    linarith only [Real.pi_pos,Real.arcsin_le_pi_div_two (c₁*ρ/‖z‖)]
  have hProfile : lensTurnAngleAtSq ρ c₁ C₁ (‖z‖^2)=A :=
    lensTurnAngleAtSq_horizontal_end hd hr
  unfold endpointTwoLipAngularRegion endpointHorizontalStripRegion
  rw [hProfile]
  rcases lt_or_gt_of_ne hoff with him | him
  · have harg : z.arg = Real.arcsin ((-z.im)/‖z‖)-Real.pi := by
      simpa only [Complex.neg_im] using Complex.arg_of_re_neg_of_im_neg hre him
    have hNo : ¬ A < z.arg := by
      have hz : z.arg < 0 := Complex.arg_neg_iff.mpr him
      linarith only [hA,hz]
    have hLower : z.arg < -A ↔ -(c₁*ρ) < z.im := by
      calc
        _ ↔ Real.arcsin ((-z.im)/‖z‖) < Real.arcsin (c₁*ρ/‖z‖) := by
          rw [harg]
          dsimp only [A]
          constructor <;> intro H <;> linarith only [H]
        _ ↔ -z.im < c₁*ρ := endpoint_asin_div_lt_iff hnorm (neg_nonneg.mpr him.le) hm.le
        _ ↔ _ := by constructor <;> intro H <;> linarith only [H]
    simp only [hNo,hLower,him,not_lt.mpr him.le,false_and,and_true,if_false]
  · have harg : z.arg = Real.pi-Real.arcsin (z.im/‖z‖) := by
      rw [Complex.arg_of_re_neg_of_im_nonneg hre him.le,Complex.neg_im,←neg_div,Real.arcsin_neg]
      ring
    have hNo : ¬ z.arg < -A := by
      have hz : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
      linarith only [hA,hz]
    have hUpper : A < z.arg ↔ z.im < c₁*ρ := by
      calc
        _ ↔ Real.arcsin (z.im/‖z‖) < Real.arcsin (c₁*ρ/‖z‖) := by
          rw [harg]
          dsimp only [A]
          constructor <;> intro H <;> linarith only [H]
        _ ↔ _ := endpoint_asin_div_lt_iff hnorm him.le hm.le
    simp only [hNo,hUpper,him,not_lt.mpr him.le,true_and,and_false,if_false]

/-- Only the region label changes description. The exact chart L,
tip A, spectral data, raw coefficient vector, normalization level
and actual right outer model stay identical on the two evaluations.
The two radial guards are hypotheses on that same chart image. -/
theorem endpointProfile_rawH_matches_collar_and_horizontal
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell : ℂ) (tipUpper : Bool) (A w : ℂ) (L : ℂ → ℂ)
    {ρ c₁ C₁ : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hSmall : 2*c₁ ≤ C₁) :
    let z := L (w-A)
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    let H := raw (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁) z) w
    (‖z‖ ≤ C₁*ρ →
      H = raw (endpointTwoLipAngularRegion tipUpper (fun _ => 2*Real.pi/3) z) w) ∧
    (2*(C₁*ρ) ≤ ‖z‖ → z.re < 0 → z.im ≠ 0 →
      H = raw (endpointHorizontalStripRegion tipUpper (c₁*ρ) z) w) := by
  intro z raw H
  constructor
  · intro hz
    have hd : 0 < C₁*ρ := mul_pos (by linarith only [hc,hSmall]) hρ
    exact congrArg (fun label => raw label w)
      (endpointTwoLipAngularRegion_profile_collar (c₁:=c₁) hd tipUpper hz)
  · intro hz hRe hIm
    exact congrArg (fun label => raw label w)
      (endpointTwoLipAngularRegion_profile_horizontal hρ hc hSmall tipUpper hz hRe hIm)

end Nuttall.DeficitI
