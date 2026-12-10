import Nuttall.DeficitILensEndpointCutoff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- Only the local transition geometry.
No global chart is assumed. -/
structure LensTransitionRange
    (ρ c₁ C₁ r : ℝ) : Prop where
  hρ : 0 < ρ
  hc : 0 < c₁
  hC : 0 < C₁
  hsmall : 2*c₁ ≤ C₁
  hlo : C₁*ρ ≤ r
  hhi : r ≤ 2*(C₁*ρ)

private def arcD (x : ℝ) : ℝ :=
  1/Real.sqrt (1-x^2)

private def arcDD (x : ℝ) : ℝ :=
  x/(Real.sqrt (1-x^2))^3

private theorem arcD_hasDerivAt
    (x : ℝ)
    (hx : 0 ≤ x)
    (hx₂ : x ≤ 1/2) :
    HasDerivAt arcD (arcDD x) x := by

  have hxSq :=
    (sq_le_sq₀ hx
      (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hx₂

  have hp : 0 < 1-x^2 := by nlinarith

  have hs : 0 < Real.sqrt (1-x^2) :=
    Real.sqrt_pos.mpr hp

  have H :=
    (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt hp.ne'

  convert
    (hasDerivAt_const x (1 : ℝ)).fun_div
      H hs.ne'
      using 1 <;>
    (try simp [arcD, arcDD]) <;>
    first | (funext y; simp [arcD, one_div]) | (field_simp [hs.ne'] <;> ring)

private theorem arc_bounds
    (x : ℝ)
    (hx : 0 ≤ x)
    (hx₂ : x ≤ 1/2) :

    (0 ≤ arcD x ∧ arcD x ≤ 2) ∧
    (0 ≤ arcDD x ∧ arcDD x ≤ 4) := by

  have hxSq :=
    (sq_le_sq₀ hx
      (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hx₂

  have hs : (1/2 : ℝ) ≤
      Real.sqrt (1-x^2) := by

    apply Real.le_sqrt_of_sq_le
    nlinarith

  have hsp : 0 < Real.sqrt (1-x^2) := by
    linarith

  have hs3 :=
    pow_le_pow_left₀
      (by norm_num : (0 : ℝ) ≤ 1/2) hs 3

  unfold arcD arcDD

  refine ⟨⟨by positivity, ?_⟩,
    ⟨by positivity, ?_⟩⟩

  · apply (div_le_iff₀ hsp).mpr
    linarith

  · apply (div_le_iff₀
      (pow_pos hsp 3)).mpr
    norm_num at hs3
    linarith

/-! Exact derivatives of β(r) = arcsin(m/r). -/

def lensBeta (m r : ℝ) : ℝ :=
  Real.arcsin (m/r)

def lensBetaD (m r : ℝ) : ℝ :=
  arcD (m/r)*(-m/r^2)

def lensBetaDD (m r : ℝ) : ℝ :=
  arcDD (m/r)*(-m/r^2)^2 +
    arcD (m/r)*(2*m/r^3)

private theorem ratio_hasDerivAt
    (m r : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ => m/x)
      (-m/r^2) r := by

  simpa only [zero_mul, mul_one, zero_sub]
    using
      (hasDerivAt_const r m).fun_div
        (hasDerivAt_id' r) hr.ne'

private theorem ratioD_hasDerivAt
    (m r : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ => -m/x^2)
      (2*m/r^3) r := by

  convert
    (hasDerivAt_const r (-m)).fun_div
      ((hasDerivAt_id' r).pow 2)
      (pow_ne_zero 2 hr.ne')
    using 1 <;>
    norm_num <;>
    field_simp [hr.ne'] <;> ring

theorem lensBeta_jet
    (m r : ℝ)
    (hr : 0 < r)
    (hx : 0 ≤ m/r)
    (hx₂ : m/r ≤ 1/2) :

    HasDerivAt (lensBeta m)
      (lensBetaD m r) r ∧

    HasDerivAt (lensBetaD m)
      (lensBetaDD m r) r := by

  have ht := ratio_hasDerivAt m r hr

  constructor

  · exact
      (Real.hasDerivAt_arcsin
        (by linarith : m/r ≠ -1)
        (by linarith : m/r ≠ 1)).comp r ht

  · have H :=
      ((arcD_hasDerivAt (m/r) hx hx₂).comp r ht).mul
          (ratioD_hasDerivAt m r hr)

    convert H using 1 <;>
      simp only [lensBetaD, lensBetaDD,
        Function.comp_apply, pow_two] <;> ring
    funext y
    simp [lensBetaD, Function.comp_apply, div_eq_mul_inv]

theorem lensBeta_bounds
    (m r : ℝ)
    (hm : 0 ≤ m)
    (hr : 0 < r)
    (hx₂ : m/r ≤ 1/2) :

    |lensBetaD m r| ≤ 1/r ∧
    |lensBetaDD m r| ≤ 3/r^2 := by

  have hx : 0 ≤ m/r :=
    div_nonneg hm hr.le

  obtain ⟨⟨hA₀,hA⟩,⟨hB₀,hB⟩⟩ :=
    arc_bounds (m/r) hx hx₂

  have htD : |-m/r^2| ≤ 1/(2*r) := by

    rw [abs_div, abs_neg,
      abs_of_nonneg hm,
      abs_of_nonneg (sq_nonneg r)]

    calc
      _ = (m/r)/r := by
        field_simp [hr.ne'] <;> ring

      _ ≤ (1/2)/r :=
        div_le_div_of_nonneg_right hx₂ hr.le

      _ = _ := by
        field_simp [hr.ne'] <;> ring

  have htDD₀ : 0 ≤ 2*m/r^3 :=
    by positivity

  have htDD : 2*m/r^3 ≤ 1/r^2 := by

    calc
      _ = (2*(m/r))/r^2 := by
        field_simp [hr.ne'] <;> ring

      _ ≤ 1/r^2 :=
        div_le_div_of_nonneg_right
          (by linarith) (sq_nonneg r)

  constructor

  · unfold lensBetaD
    rw [abs_mul, abs_of_nonneg hA₀]

    calc
      _ ≤ 2*(1/(2*r)) :=
        mul_le_mul hA htD
          (abs_nonneg _) (by norm_num)

      _ = _ := by
        field_simp [hr.ne'] <;> ring

  · unfold lensBetaDD

    calc
      _ ≤
        |arcDD (m/r)*(-m/r^2)^2| +
        |arcD (m/r)*(2*m/r^3)| :=
        abs_add_le _ _

      _ =
        arcDD (m/r)*|-m/r^2|^2 +
        arcD (m/r)*(2*m/r^3) := by

        simp only [abs_mul, abs_pow,
          abs_of_nonneg hA₀,
          abs_of_nonneg hB₀,
          abs_of_nonneg htDD₀]

      _ ≤ 4*(1/(2*r))^2+2*(1/r^2) := by

        exact add_le_add
          (mul_le_mul hB
            (pow_le_pow_left₀
              (abs_nonneg _) htD 2)
            (sq_nonneg _) (by norm_num))
          (mul_le_mul hA htDD htDD₀
            (by norm_num))

      _ = _ := by
        field_simp [hr.ne'] <;> ring

/-! Derivatives of the existing angular blend. -/

def lensAlpha (ρ c₁ C₁ r : ℝ) : ℝ :=
  lensBlend ρ c₁ r (lensCutoff ρ C₁ r)

def lensAlphaD (ρ c₁ C₁ r : ℝ) : ℝ :=
  lensCutoffD ρ C₁ r *
    (lensBeta (c₁*ρ) r-Real.pi/3) +
  lensCutoff ρ C₁ r *
    lensBetaD (c₁*ρ) r

def lensAlphaDD (ρ c₁ C₁ r : ℝ) : ℝ :=
  lensCutoffDD ρ C₁ r *
    (lensBeta (c₁*ρ) r-Real.pi/3) +
  2*lensCutoffD ρ C₁ r *
    lensBetaD (c₁*ρ) r +
  lensCutoff ρ C₁ r *
    lensBetaDD (c₁*ρ) r

private theorem lens_ratio_data
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r) :

    0 < r ∧
    0 ≤ c₁*ρ/r ∧
    c₁*ρ/r ≤ 1/2 := by

  have hr :=
    (mul_pos B.hC B.hρ).trans_le B.hlo

  refine ⟨hr, div_nonneg (mul_nonneg B.hc.le B.hρ.le) hr.le, ?_⟩

  apply (div_le_iff₀ hr).mpr

  have H :=
    mul_le_mul_of_nonneg_right
      B.hsmall B.hρ.le

  linarith [B.hlo]

theorem lensAlpha_jet
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r) :

    HasDerivAt (lensAlpha ρ c₁ C₁)
      (lensAlphaD ρ c₁ C₁ r) r ∧

    HasDerivAt (lensAlphaD ρ c₁ C₁)
      (lensAlphaDD ρ c₁ C₁ r) r := by

  obtain ⟨hr,hx,hx₂⟩ := lens_ratio_data B

  obtain ⟨hβ,hβD⟩ :=
    lensBeta_jet (c₁*ρ) r hr hx hx₂

  have ht := lensCutoff_hasDerivAt ρ C₁ r

  have htD :=
    lensCutoffD_hasDerivAt
      ρ C₁ r (mul_pos B.hC B.hρ)

  constructor

  · have H :=
      ((HasDerivAt.const_sub 1 ht).mul_const (Real.pi/3)).add
        (ht.mul hβ)

    convert H using 1 <;>
      first | (funext y; rfl) | ((try simp [lensAlpha, lensBlend, lensAlphaD, lensBeta]); ring)

  · have H :=
      (htD.mul (hβ.sub_const (Real.pi/3))).add (ht.mul hβD)

    convert H using 1 <;>
      first | (funext y; rfl) | ((try simp [lensAlphaD, lensAlphaDD]); ring)

theorem lensAlpha_bounds
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r) :

    |lensAlphaD ρ c₁ C₁ r| ≤
      5/(C₁*ρ) ∧

    |lensAlphaDD ρ c₁ C₁ r| ≤
      37/(C₁*ρ)^2 := by

  let d := C₁*ρ

  have hd : 0 < d :=
    mul_pos B.hC B.hρ

  have hdr : d ≤ r := B.hlo

  obtain ⟨hr,_,hx₂⟩ := lens_ratio_data B

  obtain ⟨hβD,hβDD⟩ :=
    lensBeta_bounds (c₁*ρ) r
      (mul_nonneg B.hc.le B.hρ.le) hr hx₂

  have hβD' : |lensBetaD (c₁*ρ) r| ≤ 1/d :=
    hβD.trans (one_div_le_one_div_of_le hd hdr)

  have hβDD' :
      |lensBetaDD (c₁*ρ) r| ≤ 3/d^2 := by

    apply hβDD.trans

    exact div_le_div_of_nonneg_left
      (by norm_num) (by positivity)
      (pow_le_pow_left₀ hd.le hdr 2)

  obtain ⟨hβpos,hβmax,_⟩ :=
    lensBlend_bounds
      ρ c₁ C₁ r 0
      B.hρ B.hc B.hC B.hsmall
      B.hlo (by norm_num) (by norm_num)

  rw [lensBlend_zero] at hβmax

  have hgap :
      |lensBeta (c₁*ρ) r-Real.pi/3| ≤ 2 := by

    unfold lensBeta

    apply abs_le.mpr
    constructor <;>
      linarith [Real.pi_le_four]

  obtain ⟨⟨ht₀,ht₁⟩,
    ⟨htD₀,htD₁⟩,htDD⟩ :=
      lensCutoff_bounds ρ C₁ r hd

  have ht : |lensCutoff ρ C₁ r| ≤ 1 := by
    rwa [abs_of_nonneg ht₀]

  have htD :
      |lensCutoffD ρ C₁ r| ≤ 2/d := by
    rwa [abs_of_nonneg htD₀]

  constructor

  · unfold lensAlphaD

    calc
      _ ≤
        |lensCutoffD ρ C₁ r *
          (lensBeta (c₁*ρ) r-Real.pi/3)| +
        |lensCutoff ρ C₁ r *
          lensBetaD (c₁*ρ) r| :=
        abs_add_le _ _

      _ ≤ (2/d)*2+1*(1/d) := by
        simp only [abs_mul]
        gcongr

      _ = _ := by
        change _ = 5/d
        ring

  · unfold lensAlphaDD

    calc
      _ ≤
        |lensCutoffDD ρ C₁ r *
          (lensBeta (c₁*ρ) r-Real.pi/3)| +
        |2*lensCutoffD ρ C₁ r *
          lensBetaD (c₁*ρ) r| +
        |lensCutoff ρ C₁ r *
          lensBetaDD (c₁*ρ) r| :=

        (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)

      _ ≤
        (15/d^2)*2 +
        2*(2/d)*(1/d) +
        1*(3/d^2) := by

        simp only [abs_mul,
          abs_of_nonneg (by norm_num :
            (0 : ℝ) ≤ 2)]
        gcongr

      _ = _ := by
        change _ = 37/d^2
        field_simp [hd.ne'] <;> ring

/-! Preserve both angular directions. -/

def lensTheta (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℝ :=
  lensAngle upper (lensAlpha ρ c₁ C₁ r)

def lensThetaD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℝ :=
  if upper then -lensAlphaD ρ c₁ C₁ r
  else lensAlphaD ρ c₁ C₁ r

def lensThetaDD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℝ :=
  if upper then -lensAlphaDD ρ c₁ C₁ r
  else lensAlphaDD ρ c₁ C₁ r

theorem lensTheta_jet
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r)
    (upper : Bool) :

    HasDerivAt (lensTheta ρ c₁ C₁ upper)
      (lensThetaD ρ c₁ C₁ upper r) r ∧

    HasDerivAt (lensThetaD ρ c₁ C₁ upper)
      (lensThetaDD ρ c₁ C₁ upper r) r := by

  obtain ⟨hA,hAD⟩ := lensAlpha_jet B

  cases upper
  · constructor
    · change HasDerivAt (fun x => -(Real.pi - lensAlpha ρ c₁ C₁ x))
        (lensAlphaD ρ c₁ C₁ r) r
      convert hA.sub_const Real.pi using 1
      funext y
      ring
    · exact hAD
  · constructor
    · change HasDerivAt (fun x => Real.pi - lensAlpha ρ c₁ C₁ x)
        (-lensAlphaD ρ c₁ C₁ r) r
      exact HasDerivAt.const_sub Real.pi hA
    · change HasDerivAt (-lensAlphaD ρ c₁ C₁) (-lensAlphaDD ρ c₁ C₁ r) r
      exact hAD.neg

/-! Exact complex derivatives in the chart. -/

def lensPolarPhase (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  Complex.exp
    ((lensTheta ρ c₁ C₁ upper r : ℂ)*Complex.I)

def lensAngularD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  (lensThetaD ρ c₁ C₁ upper r : ℂ)*Complex.I

def lensAngularDD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  (lensThetaDD ρ c₁ C₁ upper r : ℂ)*Complex.I

def lensTransitionD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  lensPolarPhase ρ c₁ C₁ upper r *
    (1+(r : ℂ)*lensAngularD ρ c₁ C₁ upper r)

def lensTransitionDD (ρ c₁ C₁ : ℝ)
    (upper : Bool) (r : ℝ) : ℂ :=
  lensPolarPhase ρ c₁ C₁ upper r *
    (2*lensAngularD ρ c₁ C₁ upper r +
      (r : ℂ)*lensAngularDD ρ c₁ C₁ upper r +
      (r : ℂ)*(lensAngularD ρ c₁ C₁ upper r)^2)

theorem lensTransition_jet
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r)
    (upper : Bool) :

    HasDerivAt (lensTransition ρ c₁ C₁ upper)
      (lensTransitionD ρ c₁ C₁ upper r) r ∧

    HasDerivAt (lensTransitionD ρ c₁ C₁ upper)
      (lensTransitionDD ρ c₁ C₁ upper r) r := by

  obtain ⟨hθ,hθD⟩ := lensTheta_jet B upper

  have hE :
      HasDerivAt (lensPolarPhase ρ c₁ C₁ upper)
        (lensPolarPhase ρ c₁ C₁ upper r *
          lensAngularD ρ c₁ C₁ upper r) r :=

    (hθ.ofReal_comp.mul_const Complex.I).cexp

  have hv :
      HasDerivAt (lensAngularD ρ c₁ C₁ upper)
        (lensAngularDD ρ c₁ C₁ upper r) r :=
    hθD.ofReal_comp.mul_const Complex.I

  have hcast :
      HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by

    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' r).ofReal_comp

  constructor

  · convert hcast.mul hE using 1

    · funext x
      simp [lensTransition, lensPoint,
        lensPolarPhase, lensTheta, lensAlpha,
        Complex.exp_ofReal_mul_I]

    · unfold lensTransitionD
      ring

  · have H :=
      hE.mul
        ((hasDerivAt_const r (1 : ℂ)).add (hcast.mul hv))

    convert H using 1 <;>
      first | (funext y; rfl) | ((try simp [lensTransitionD, lensTransitionDD, Pi.mul_apply, Pi.add_apply, one_mul, zero_add]); ring)

/-- Quantitative regularity of both chart curves. -/
theorem lensTransition_norm_bounds
    {ρ c₁ C₁ r : ℝ}
    (B : LensTransitionRange ρ c₁ C₁ r)
    (upper : Bool) :

    (1 ≤ ‖lensTransitionD ρ c₁ C₁ upper r‖ ∧
      ‖lensTransitionD ρ c₁ C₁ upper r‖ ≤ 11) ∧

    ‖lensTransitionDD ρ c₁ C₁ upper r‖ ≤
      134/(C₁*ρ) := by

  let d := C₁*ρ

  have hd : 0 < d := mul_pos B.hC B.hρ
  have hr : 0 < r := hd.trans_le B.hlo
  have hhi : r ≤ 2*d := B.hhi

  have hθ :
      |lensThetaD ρ c₁ C₁ upper r| ≤ 5/d ∧
      |lensThetaDD ρ c₁ C₁ upper r| ≤ 37/d^2 := by

    cases upper <;>
      simpa [lensThetaD,lensThetaDD] using
        lensAlpha_bounds B

  let v := lensAngularD ρ c₁ C₁ upper r
  let a := lensAngularDD ρ c₁ C₁ upper r

  have hv : ‖v‖ ≤ 5/d := by
    simpa [v, lensAngularD, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
      using hθ.1

  have ha : ‖a‖ ≤ 37/d^2 := by
    simpa [a, lensAngularDD, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
      using hθ.2

  have hE :
      ‖lensPolarPhase ρ c₁ C₁ upper r‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _

  have hD :
      ‖lensTransitionD ρ c₁ C₁ upper r‖ =
        ‖(1 : ℂ)+(r : ℂ)*v‖ := by

    rw [lensTransitionD, norm_mul, hE, one_mul]

  have hregular :
      (1 : ℝ) ≤ ‖(1 : ℂ)+(r : ℂ)*v‖ := by

    apply (sq_le_sq₀
      (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg _)).mp

    rw [Complex.sq_norm]

    change
      (1 : ℝ)^2 ≤
        Complex.normSq
          (1+(r : ℂ)*
            ((lensThetaD ρ c₁ C₁ upper r : ℂ)*
              Complex.I))

    rw [← mul_assoc, ← Complex.ofReal_mul]

    change
      (1 : ℝ)^2 ≤
        Complex.normSq
          ((1 : ℝ) + (r*
            lensThetaD ρ c₁ C₁ upper r : ℝ) *
              Complex.I)

    rw [Complex.normSq_add_mul_I]

    nlinarith [
      sq_nonneg
        (r*lensThetaD ρ c₁ C₁ upper r)]

  refine ⟨⟨?_, ?_⟩, ?_⟩

  · rw [hD]
    exact hregular

  · rw [hD]

    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ)*v‖ :=
        norm_add_le _ _

      _ = 1+r*‖v‖ := by
        rw [norm_one,norm_mul, Complex.norm_of_nonneg hr.le]

      _ ≤ 1+(2*d)*(5/d) := by
        gcongr

      _ = 11 := by
        field_simp [hd.ne'] <;> ring

  · change
      ‖lensPolarPhase ρ c₁ C₁ upper r *
        (2*v+(r : ℂ)*a+(r : ℂ)*v^2)‖ ≤
          134/d

    rw [norm_mul,hE,one_mul]

    calc
      _ ≤
        ‖(2 : ℂ)*v‖ +
        ‖(r : ℂ)*a‖ +
        ‖(r : ℂ)*v^2‖ :=

        (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)

      _ = 2*‖v‖+r*‖a‖+r*‖v‖^2 := by

        norm_num [norm_mul,norm_pow,
          Complex.norm_of_nonneg hr.le, abs_of_nonneg hr.le]

      _ ≤
        2*(5/d)+(2*d)*(37/d^2) +
          (2*d)*(5/d)^2 := by

        gcongr

      _ = _ := by
        field_simp [hd.ne'] <;> ring

/-! Independent transport through an inverse chart. -/

/-- The inverse chart must supply its actual
complex first and second derivatives.

No existence or uniformity of such a chart
is inferred from the local curve. -/
theorem lens_inverse_chart_jet
    (l lD lDD : ℝ → ℂ)
    (Z ZD ZDD : ℂ → ℂ)
    (r d mZ MZ BZ : ℝ)

    (hd : 0 < d)
    (hm : 0 < mZ)

    (hl :
      HasDerivAt l (lD r) r)
    (hlD :
      HasDerivAt lD (lDD r) r)

    (hspeed :
      1 ≤ ‖lD r‖ ∧ ‖lD r‖ ≤ 11)
    (hacc :
      ‖lDD r‖ ≤ 134/d)

    (hZ :
      HasDerivAt Z (ZD (l r)) (l r))
    (hZD :
      HasDerivAt ZD (ZDD (l r)) (l r))

    (hZnorm :
      mZ ≤ ‖ZD (l r)‖ ∧
      ‖ZD (l r)‖ ≤ MZ)
    (hZDD :
      ‖ZDD (l r)‖ ≤ BZ) :

    HasDerivAt (fun x => Z (l x))
      (ZD (l r)*lD r) r ∧

    HasDerivAt
      (fun x => ZD (l x)*lD x)
      (ZDD (l r)*(lD r)^2 +
        ZD (l r)*lDD r) r ∧

    (mZ ≤ ‖ZD (l r)*lD r‖ ∧
      ‖ZD (l r)*lD r‖ ≤ 11*MZ) ∧

    ‖ZDD (l r)*(lD r)^2 +
      ZD (l r)*lDD r‖ ≤
        121*BZ+134*MZ/d := by

  have hMZ : 0 ≤ MZ :=
    (norm_nonneg _).trans hZnorm.2

  have hBZ : 0 ≤ BZ :=
    (norm_nonneg _).trans hZDD

  refine ⟨hZ.comp r hl, ?_,
    ⟨?_, ?_⟩, ?_⟩

  · have H := (hZD.comp r hl).mul hlD

    convert H using 1 <;> first | (funext y; rfl) | ((try simp [Function.comp_apply, pow_two]); ring)

  · rw [norm_mul]

    calc
      mZ = mZ*1 := by ring
      _ ≤ _ :=
        mul_le_mul hZnorm.1 hspeed.1
          zero_le_one (norm_nonneg _)

  · rw [norm_mul]

    calc
      _ ≤ MZ*11 :=
        mul_le_mul hZnorm.2 hspeed.2
          (norm_nonneg _) hMZ

      _ = _ := by ring

  · calc
      _ ≤ ‖ZDD (l r)*(lD r)^2‖ +
            ‖ZD (l r)*lDD r‖ :=
        norm_add_le _ _

      _ = ‖ZDD (l r)‖*‖lD r‖^2 +
            ‖ZD (l r)‖*‖lDD r‖ := by
        simp only [norm_mul,norm_pow]

      _ ≤ BZ*11^2+MZ*(134/d) := by
        gcongr <;> first | exact hspeed.2 | exact hZnorm.2 | assumption

      _ = _ := by ring

end

end Nuttall.DeficitI.LensEndpointAngles


