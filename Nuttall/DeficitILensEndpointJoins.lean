import Nuttall.DeficitILensEndpointDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

namespace Nuttall.DeficitI.LensEndpointAngles

open Set Filter

noncomputable section

/-! Inner straight ray. -/

def lensRayDir (upper : Bool) : ℂ :=
  Complex.exp
    ((lensAngle upper (Real.pi/3) : ℂ)*Complex.I)

def lensRay (upper : Bool) (r : ℝ) : ℂ :=
  (r : ℂ)*lensRayDir upper

theorem lensRay_angle (upper : Bool) :
    lensAngle upper (Real.pi/3) =
      if upper then 2*Real.pi/3
      else -(2*Real.pi/3) := by
  cases upper <;> simp [lensAngle] <;> ring

theorem lensRay_jet (upper : Bool) (r : ℝ) :
    HasDerivAt (lensRay upper)
      (lensRayDir upper) r ∧
    HasDerivAt
      (fun _ : ℝ => lensRayDir upper) 0 r := by

  have hcast :
      HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' r).ofReal_comp

  exact ⟨
    by
      change HasDerivAt (fun y : ℝ => (y : ℂ) * lensRayDir upper) (lensRayDir upper) r
      simpa only [one_mul] using hcast.mul_const (lensRayDir upper),
    hasDerivAt_const _ _⟩

/-- Exact agreement with the inner ray,
including both derivatives at r = C₁ρ. -/
theorem lensTransition_left_join
    (ρ c₁ C₁ r : ℝ) (upper : Bool)
    (hd : 0 < C₁*ρ)
    (hr : r ≤ C₁*ρ) :

    lensTransition ρ c₁ C₁ upper r =
      lensRay upper r ∧

    lensTransitionD ρ c₁ C₁ upper r =
      lensRayDir upper ∧

    lensTransitionDD ρ c₁ C₁ upper r = 0 := by

  obtain ⟨ht,htD,htDD⟩ :=
    lensCutoff_left ρ C₁ r hd hr

  have ha :
      lensAlpha ρ c₁ C₁ r = Real.pi/3 := by
    simp [lensAlpha, ht]

  have haD :
      lensAlphaD ρ c₁ C₁ r = 0 := by
    simp [lensAlphaD, ht, htD]

  have haDD :
      lensAlphaDD ρ c₁ C₁ r = 0 := by
    simp [lensAlphaDD, ht, htD, htDD]

  refine ⟨?_, ?_, ?_⟩

  · simp [lensTransition, lensRay, lensRayDir,
      lensPoint, ht, Complex.exp_ofReal_mul_I]

  · cases upper <;>
      simp [lensTransitionD, lensPolarPhase,
        lensTheta, lensAngularD, lensThetaD,
        ha, haD, lensRayDir]

  · cases upper <;>
      simp [lensTransitionDD, lensAngularD,
        lensAngularDD, lensThetaD, lensThetaDD,
        haD, haDD]

/-! Outer horizontal branches. -/

def lensHeight (m : ℝ) (upper : Bool) : ℝ :=
  if upper then m else -m

def lensHorizontal (m : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  ((-Real.sqrt (r^2-m^2) : ℝ) : ℂ) +
    (lensHeight m upper : ℂ)*Complex.I

def lensHorizontalD (m r : ℝ) : ℂ :=
  ((-r/Real.sqrt (r^2-m^2) : ℝ) : ℂ)

def lensHorizontalDD (m r : ℝ) : ℂ :=
  ((m^2/(Real.sqrt (r^2-m^2))^3 : ℝ) : ℂ)

private theorem horizontal_radicand_pos
    {m r : ℝ} (hm : 0 ≤ m) (hr : m < r) :
    0 < r^2-m^2 := by

  have H := mul_pos
    (sub_pos.mpr hr)
    (show 0 < r+m by linarith)

  nlinarith only [H]

@[simp]
theorem lensHorizontal_re
    (m r : ℝ) (upper : Bool) :
    (lensHorizontal m upper r).re =
      -Real.sqrt (r^2-m^2) := by
  simp [lensHorizontal, Complex.mul_re]

@[simp]
theorem lensHorizontal_im
    (m r : ℝ) (upper : Bool) :
    (lensHorizontal m upper r).im =
      lensHeight m upper := by
  simp [lensHorizontal, Complex.mul_im]

/-- Exact point identification in the chart. -/
theorem lensBeta_polar_eq_horizontal
    (m r : ℝ) (upper : Bool)
    (hm : 0 ≤ m)
    (hmr : m < r) :

    lensPoint r upper (lensBeta m r) =
      lensHorizontal m upper r := by

  have hr : 0 < r := hm.trans_lt hmr

  have hp := horizontal_radicand_pos hm hmr

  have hx : 0 ≤ m/r := div_nonneg hm hr.le

  have hx₁ : m/r ≤ 1 := by
    apply (div_le_iff₀ hr).mpr
    simpa using hmr.le

  have hsin :
      Real.sin (Real.arcsin (m/r)) = m/r :=
    Real.sin_arcsin (by linarith) hx₁

  have hsqrt :
      Real.sqrt (1-(m/r)^2) =
        Real.sqrt (r^2-m^2)/r := by

    rw [show 1-(m/r)^2 = (r^2-m^2)/r^2 by
      field_simp [hr.ne'] <;> ring,
      Real.sqrt_div hp.le,
      Real.sqrt_sq hr.le]

  cases upper <;>
    apply Complex.ext <;>
    simp [lensPoint, lensAngle, lensBeta,
      lensHorizontal, lensHeight,
      Real.cos_neg, Real.sin_neg,
      Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_arcsin, hsin, hsqrt,
      Complex.mul_re, Complex.mul_im] <;>
    field_simp [hr.ne'] <;> ring

/-- Exact first and second derivatives
of either horizontal branch. -/
theorem lensHorizontal_jet
    (m r : ℝ) (upper : Bool)
    (hm : 0 ≤ m)
    (hmr : m < r) :

    HasDerivAt (lensHorizontal m upper)
      (lensHorizontalD m r) r ∧

    HasDerivAt (lensHorizontalD m)
      (lensHorizontalDD m r) r := by

  let S : ℝ → ℝ :=
    fun x => Real.sqrt (x^2-m^2)

  have hp := horizontal_radicand_pos hm hmr

  have hs : 0 < S r :=
    Real.sqrt_pos.mpr hp

  have hsq : (S r)^2 = r^2-m^2 :=
    Real.sq_sqrt hp.le

  have hS : HasDerivAt S (r/S r) r := by

    have H :=
      (((hasDerivAt_id' r).pow 2).sub_const (m^2)).sqrt hp.ne'

    convert H using 1 <;>
      first
      | rfl
      | (simp [S] <;>
          field_simp [hs.ne'] <;> ring)

  have hdd :
      ((-1)*S r-(-r)*(r/S r))/(S r)^2 =
        m^2/(S r)^3 := by

    calc
      _ = (r^2-(S r)^2)/(S r)^3 := by
        field_simp [hs.ne'] <;> ring

      _ = _ := by rw [hsq]; ring

  have hD :
      HasDerivAt (fun x : ℝ => -x/S x)
        (m^2/(S r)^3) r := by

    rw [← hdd]

    exact ((hasDerivAt_id' r).neg).fun_div hS hs.ne'

  constructor

  · change HasDerivAt
      (fun x : ℝ => ((-S x : ℝ) : ℂ) + (lensHeight m upper : ℂ) * Complex.I)
      ((-r / S r : ℝ) : ℂ) r
    rw [neg_div]
    have hn : HasDerivAt (fun x : ℝ => -S x) (-(r / S r)) r := hS.neg
    exact hn.ofReal_comp.add_const ((lensHeight m upper : ℂ)*Complex.I)

  · change HasDerivAt (fun x : ℝ => ((-x/S x : ℝ) : ℂ)) ((m^2/(S r)^3 : ℝ) : ℂ) r
    exact hD.ofReal_comp

/-! Identify the existing transition jets. -/

/-- Agreement throughout the outer region.

The first derivative is identified using the
already proved beta jet and derivative uniqueness.
The cutoff is not differentiated again. -/
theorem lensTransition_right_value_D
    (ρ c₁ C₁ r : ℝ) (upper : Bool)
    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hC : 0 < C₁)
    (hsmall : 2*c₁ ≤ C₁)
    (hright : 2*(C₁*ρ) ≤ r) :

    lensTransition ρ c₁ C₁ upper r =
      lensHorizontal (c₁*ρ) upper r ∧

    lensTransitionD ρ c₁ C₁ upper r =
      lensHorizontalD (c₁*ρ) r := by

  let m := c₁*ρ

  have hd : 0 < C₁*ρ := mul_pos hC hρ
  have hm : 0 < m := mul_pos hc hρ

  have hmd : 2*m ≤ C₁*ρ := by
    dsimp [m]
    nlinarith only [
      mul_le_mul_of_nonneg_right hsmall hρ.le]

  have hmr : m < r := by linarith

  have hr : 0 < r := hm.trans hmr

  have hx : 0 ≤ m/r :=
    div_nonneg hm.le hr.le

  have hx₂ : m/r ≤ 1/2 := by
    apply (div_le_iff₀ hr).mpr
    linarith

  obtain ⟨ht,htD,_⟩ :=
    lensCutoff_right ρ C₁ r hd hright

  have ha :
      lensAlpha ρ c₁ C₁ r = lensBeta m r := by
    simp [lensAlpha, ht, lensBeta, m]

  have haD :
      lensAlphaD ρ c₁ C₁ r = lensBetaD m r := by
    simp [lensAlphaD, ht, htD, m]

  have hβ := (lensBeta_jet m r hr hx hx₂).1

  have hθ :
      HasDerivAt
        (fun x => lensAngle upper (lensBeta m x))
        (lensThetaD ρ c₁ C₁ upper r) r := by

    cases upper

    · simp only [lensThetaD,
        Bool.false_eq_true, if_false, haD]

      change HasDerivAt
        (fun x => -(Real.pi-lensBeta m x))
        (lensBetaD m r) r

      convert hβ.sub_const Real.pi using 1
      funext x
      ring

    · simpa only [lensAngle, lensThetaD,
        if_true, haD] using
          HasDerivAt.const_sub Real.pi hβ

  have hcast :
      HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' r).ofReal_comp

  have hp :
      HasDerivAt
        (fun x => lensPoint x upper (lensBeta m x))
        (lensTransitionD ρ c₁ C₁ upper r) r := by

    have H :=
      hcast.mul
        (hθ.ofReal_comp.mul_const Complex.I).cexp

    convert H using 1

    · funext x
      simp [lensPoint, Complex.exp_ofReal_mul_I]

    · unfold lensTransitionD lensPolarPhase
        lensTheta lensAngularD

      rw [ha]
      ring

  have hp' :
      HasDerivAt (lensHorizontal m upper)
        (lensTransitionD ρ c₁ C₁ upper r) r := by

    apply hp.congr_of_eventuallyEq

    filter_upwards [Ioi_mem_nhds hmr] with x hx

    exact
      (lensBeta_polar_eq_horizontal
        m x upper hm.le hx).symm

  constructor

  · change lensPoint r upper
      (lensAlpha ρ c₁ C₁ r) = _

    rw [ha]

    exact lensBeta_polar_eq_horizontal
      m r upper hm.le hmr

  · exact hp'.unique
      (lensHorizontal_jet
        m r upper hm.le hmr).1

/-- Exact C² joining at r = 2 C₁ρ.

Second derivative uniqueness on the closed
right half-line avoids a duplicate C² proof. -/
theorem lensTransition_right_join
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r)
    (hright : 2*(C₁*ρ) ≤ r)
    (upper : Bool) :

    lensTransition ρ c₁ C₁ upper r =
      lensHorizontal (c₁*ρ) upper r ∧

    lensTransitionD ρ c₁ C₁ upper r =
      lensHorizontalD (c₁*ρ) r ∧

    lensTransitionDD ρ c₁ C₁ upper r =
      lensHorizontalDD (c₁*ρ) r := by

  obtain ⟨hvalue,hD⟩ :=
    lensTransition_right_value_D
      ρ c₁ C₁ r upper
      B.hρ B.hc B.hC B.hsmall hright

  have hm : 0 < c₁*ρ :=
    mul_pos B.hc B.hρ

  have hmd :=
    mul_le_mul_of_nonneg_right
      B.hsmall B.hρ.le

  have hmr : c₁*ρ < r := by
    nlinarith only [hm, hmd, hright]

  have hT :=
    (lensTransition_jet B upper).2

  have hH :=
    (lensHorizontal_jet
      (c₁*ρ) r upper hm.le hmr).2

  have hH' :
      HasDerivWithinAt
        (lensTransitionD ρ c₁ C₁ upper)
        (lensHorizontalDD (c₁*ρ) r)
        (Ici r) r := by

    apply hH.hasDerivWithinAt.congr_of_mem

    · intro x hx

      exact (lensTransition_right_value_D
        ρ c₁ C₁ x upper
        B.hρ B.hc B.hC B.hsmall
        (hright.trans hx)).2

    · exact (show r ∈ Set.Ici r from Set.mem_Ici.mpr (le_refl r))

  refine ⟨hvalue,hD,?_⟩

  exact (uniqueDiffWithinAt_Ici r).eq_deriv _
    hT.hasDerivWithinAt hH'

/-! Directional separation on horizontal pieces. -/

/-- The horizontal coordinate decreases by at
least the increase of the radial parameter.

Both branch signs have the same real coordinate. -/
theorem lensHorizontal_real_gap
    (m r s : ℝ) (upper₁ upper₂ : Bool)
    (hm : 0 ≤ m)
    (hmr : m < r)
    (hrs : r ≤ s) :

    s-r ≤
      (lensHorizontal m upper₁ r).re -
      (lensHorizontal m upper₂ s).re := by

  let u := Real.sqrt (r^2-m^2)
  let v := Real.sqrt (s^2-m^2)

  have hr : 0 < r := hm.trans_lt hmr
  have hs : 0 < s := hr.trans_le hrs

  have hu2 : u^2 = r^2-m^2 :=
    Real.sq_sqrt
      (horizontal_radicand_pos hm hmr).le

  have hv2 : v^2 = s^2-m^2 :=
    Real.sq_sqrt
      (horizontal_radicand_pos hm
        (hmr.trans_le hrs)).le

  have hrsq : r^2 ≤ s^2 :=
    pow_le_pow_left₀ hr.le hrs 2

  have huv : u ≤ v :=
    Real.sqrt_le_sqrt (by linarith)

  have hur : u ≤ r := by

    calc
      u ≤ Real.sqrt (r^2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m] :
          r^2-m^2 ≤ r^2)

      _ = r := Real.sqrt_sq hr.le

  have hvs : v ≤ s := by

    calc
      v ≤ Real.sqrt (s^2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m] :
          s^2-m^2 ≤ s^2)

      _ = s := Real.sqrt_sq hs.le

  have H :
      (s-r)*(s+r) ≤ (v-u)*(s+r) := by

    calc
      _ = (v-u)*(v+u) := by
        nlinarith only [hu2,hv2]

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (by linarith)
          (sub_nonneg.mpr huv)

  have hgap : s-r ≤ v-u :=
    (mul_le_mul_iff_left₀
      (show 0 < s+r by linarith)).mp H

  rw [lensHorizontal_re,lensHorizontal_re]

  change s-r ≤ -u-(-v)

  linarith

theorem lensHorizontal_strictAntiOn
    (m : ℝ) (upper : Bool)
    (hm : 0 ≤ m) :

    StrictAntiOn
      (fun r => (lensHorizontal m upper r).re)
      (Ioi m) := by

  intro r hr s hs hrs

  have H := lensHorizontal_real_gap
    m r s upper upper hm hr hrs.le

  linarith

/-- Directional chord bound, including points
on different horizontal branches. -/
theorem lensHorizontal_chord_lower
    (m r s : ℝ) (upper₁ upper₂ : Bool)
    (hm : 0 ≤ m)
    (hmr : m < r)
    (hrs : r ≤ s) :

    s-r ≤ ‖lensHorizontal m upper₁ r -
      lensHorizontal m upper₂ s‖ := by

  have H := lensHorizontal_real_gap
    m r s upper₁ upper₂ hm hmr hrs

  exact H.trans
    ((le_abs_self _).trans
      (by
        simpa only [Complex.sub_re] using
          Complex.abs_re_le_norm
            (lensHorizontal m upper₁ r -
              lensHorizontal m upper₂ s)))

/-- The two horizontal branches are separated
by at least twice the fixed displacement. -/
theorem lensHorizontal_opposite_gap
    (m r s : ℝ) (hm : 0 ≤ m) :

    2*m ≤ ‖lensHorizontal m true r -
      lensHorizontal m false s‖ := by

  have hi :
      (lensHorizontal m true r -
        lensHorizontal m false s).im = 2*m := by

    simp [Complex.sub_im,lensHeight] <;> ring

  have H := Complex.abs_im_le_norm
    (lensHorizontal m true r -
      lensHorizontal m false s)

  rwa [hi, abs_of_nonneg (by positivity)] at H

/-- The opposite-branch gap is attained
at equal radial parameters. -/
theorem lensHorizontal_same_radius_gap
    (m r : ℝ) (hm : 0 ≤ m) :

    ‖lensHorizontal m true r -
      lensHorizontal m false r‖ = 2*m := by

  have H :
      lensHorizontal m true r -
        lensHorizontal m false r =
          ((2*m : ℝ) : ℂ)*Complex.I := by

    apply Complex.ext <;>
      simp [lensHorizontal,lensHeight,
        Complex.mul_re,Complex.mul_im] <;> ring

  rw [H,norm_mul,Complex.norm_of_nonneg
      (by positivity),Complex.norm_I,mul_one]

/-- Directional separation of two pieces
meeting at a common radial parameter a. -/
theorem lensHorizontal_touching_gap
    (m a s t : ℝ) (upper : Bool)
    (hm : 0 ≤ m)
    (hleft : m < a-s)
    (hs : 0 ≤ s)
    (ht : 0 ≤ t) :

    s+t ≤ ‖lensHorizontal m upper (a-s) -
      lensHorizontal m upper (a+t)‖ := by

  have H := lensHorizontal_chord_lower
    m (a-s) (a+t) upper upper hm hleft
    (by linarith)

  linarith only [H]

/-! Conditional metric transport.

No global injectivity or bilipschitz property
of the physical inverse chart is asserted. -/

theorem lens_gap_through_inverse
    (Z : ℂ → ℂ)
    (z w : ℂ) (L mZ : ℝ)
    (hmZ : 0 ≤ mZ)
    (hgap : L ≤ ‖z-w‖)
    (hZ : mZ*‖z-w‖ ≤ ‖Z z-Z w‖) :

    mZ*L ≤ ‖Z z-Z w‖ :=

  (mul_le_mul_of_nonneg_left hgap hmZ).trans hZ

end

end Nuttall.DeficitI.LensEndpointAngles


