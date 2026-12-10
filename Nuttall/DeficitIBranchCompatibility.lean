import Nuttall.DeficitIVerticalRoot
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

namespace Nuttall.DeficitI.BranchCompatibility

open Complex Set MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open scoped Interval Topology

noncomputable section

/-- Positive-real-part root on the right
satisfies the normalized branch inequality. -/
theorem positive_root_gap
    {X U : ℂ} {b : ℝ}
    (hb : 0 < b)
    (hx : 0 < X.re)
    (hu : 0 < U.re)
    (hsq : U^2 = X^2+(b : ℂ)^2) :
    ‖X-U‖ < b := by

  have hi := congrArg Complex.im hsq
  simp only [pow_two, Complex.mul_im,
    Complex.add_im, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero] at hi

  have hxy : X.re*X.im = U.re*U.im := by
    nlinarith only [hi]

  have hm :
      X.re*(X.im*U.im) =
        U.re*U.im^2 := by
    calc
      _ = (X.re*X.im)*U.im := by ring
      _ = (U.re*U.im)*U.im := by rw [hxy]
      _ = _ := by ring

  have hnon : 0 ≤ X.im*U.im := by
    by_contra! H
    have H' := mul_neg_of_pos_of_neg hx H
    rw [hm] at H'
    exact (not_lt_of_ge
      (mul_nonneg hu.le (sq_nonneg _))) H'

  have hdot :
      0 < X.re*U.re+X.im*U.im :=
    add_pos_of_pos_of_nonneg
      (mul_pos hx hu) hnon

  have hcmp2 :
      ‖X-U‖^2 < ‖X+U‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    nlinarith only [hdot]

  have hcmp : ‖X-U‖ < ‖X+U‖ := by
    by_contra! H
    have H' := mul_nonneg
      (sub_nonneg.mpr H)
      (add_nonneg (norm_nonneg (X-U))
        (norm_nonneg (X+U)))
    nlinarith only [hcmp2, H']

  have hp :
      (X-U)*(X+U) = -(b : ℂ)^2 := by
    calc
      _ = X^2-U^2 := by ring
      _ = _ := by rw [hsq]; ring

  have hnorm := congrArg
    (fun z : ℂ => ‖z‖) hp

  rw [norm_mul, norm_neg, norm_pow,
    Complex.norm_of_nonneg hb.le] at hnorm

  by_contra! H
  have H₁ := mul_le_mul H H hb.le
    (norm_nonneg (X-U))
  have H₂ := mul_lt_mul_of_pos_left
    hcmp (hb.trans_le H)
  nlinarith only [hnorm, H₁, H₂]

def stripRoot (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log
    (radicand a b z)/2)

theorem radicand_re_pos
    {a b : ℝ} {z : ℂ}
    (hy : z.im ∈ Ioo (-b) b) :
    0 < (radicand a b z).re := by
  have H := mul_pos
    (sub_pos.mpr hy.2)
    (show 0 < b+z.im by
      linarith [hy.1])
  simp only [radicand, pow_two,
    Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith only [H, sq_nonneg (z.re-a)]

theorem stripRoot_data
    {a b : ℝ} {z : ℂ}
    (hy : z.im ∈ Ioo (-b) b) :
    stripRoot a b z ^ 2 =
      radicand a b z ∧
    0 < (stripRoot a b z).re := by

  have hp := radicand_re_pos
    (a := a) hy

  have hs : radicand a b z ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl hp)

  have hne := Complex.slitPlane_ne_zero hs

  constructor
  · unfold stripRoot
    rw [pow_two, ← Complex.exp_add,
      show Complex.log (radicand a b z)/2 +
        Complex.log (radicand a b z)/2 =
          Complex.log (radicand a b z) by ring,
      Complex.exp_log hne]

  · have hlo := Complex.neg_pi_lt_arg
        (radicand a b z)
    have hhi : (radicand a b z).arg <
        Real.pi :=
      Complex.arg_lt_pi_iff.mpr
        (Or.inl hp.le)

    have him :
        (Complex.log (radicand a b z)/2).im =
          (radicand a b z).arg/2 := by
      rw [show (2 : ℂ) =
        ((2 : ℝ) : ℂ) by norm_num,
        Complex.div_ofReal_im,
        Complex.log_im]

    unfold stripRoot
    rw [Complex.exp_re, him]

    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith, by linarith⟩)

theorem right_strip_root_eq
    {a b : ℝ} {z : ℂ}
    (hb : 0 < b)
    (hx : a < z.re)
    (hy : z.im ∈ Ioo (-b) b) :
    verticalRoot a b z = stripRoot a b z := by

  obtain ⟨hsq, hre⟩ :=
    stripRoot_data (a := a) hy

  have hg := positive_root_gap
    (X := z-(a : ℂ)) hb
    (by simpa using sub_pos.mpr hx)
    hre hsq

  have hs : rootSpec a b z
      (stripRoot a b z) :=
    ⟨hsq, hg⟩

  exact rootSpec_unique hb
    (verticalRoot_spec_of_exists ⟨_, hs⟩)
    hs

theorem left_strip_root_eq
    {a b : ℝ} {z : ℂ}
    (hb : 0 < b)
    (hx : z.re < a)
    (hy : z.im ∈ Ioo (-b) b) :
    verticalRoot a b z = -stripRoot a b z := by

  obtain ⟨hsq, hre⟩ :=
    stripRoot_data (a := a) hy

  have hs' :
      stripRoot a b z ^ 2 =
        (-(z-(a : ℂ)))^2+(b : ℂ)^2 := by
    rw [hsq]
    unfold radicand
    ring

  have hg := positive_root_gap
    (X := -(z-(a : ℂ))) hb
    (by simp [Complex.sub_re]; linarith)
    hre hs'

  rw [show -(z-(a : ℂ))-stripRoot a b z =
    -(z-(a : ℂ)-(-stripRoot a b z)) by ring,
    norm_neg] at hg

  have hs : rootSpec a b z
      (-stripRoot a b z) :=
    ⟨by simpa using hsq, hg⟩

  exact rootSpec_unique hb
    (verticalRoot_spec_of_exists ⟨_, hs⟩)
    hs

theorem stripRoot_diff
    {a b : ℝ} {z : ℂ}
    (hy : z.im ∈ Ioo (-b) b) :
    DifferentiableAt ℂ (stripRoot a b) z := by

  have hp := radicand_re_pos
    (a := a) hy

  have hs : radicand a b z ∈
      Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl hp)

  have hd : DifferentiableAt ℂ
      (radicand a b) z := by
    unfold radicand
    fun_prop

  have hl :=
    (Complex.differentiableAt_log hs).comp
      z hd

  exact (hl.div_const (2 : ℂ)).cexp

/-- An open convex domain containing the
truncated deformation and excluding the pole. -/
def deformationDomain (b : ℝ) (w : ℂ) :
    Set ℂ :=
  (Complex.im ⁻¹' Ioo (-b) b) ∩
  (Complex.re ⁻¹' Iio w.re)

theorem deformationDomain_convex
    (b : ℝ) (w : ℂ) :
    Convex ℝ (deformationDomain b w) := by
  unfold deformationDomain
  exact
    ((convex_Ioo (-b) b).linear_preimage
      Complex.imCLM.toLinearMap).inter
    ((convex_Iio w.re).linear_preimage
      Complex.reCLM.toLinearMap)

theorem deformationDomain_open
    (b : ℝ) (w : ℂ) :
    IsOpen (deformationDomain b w) := by
  unfold deformationDomain
  exact
    (isOpen_Ioo.preimage Complex.continuous_im).inter
    (isOpen_Iio.preimage Complex.continuous_re)

def deformationKernel (a b : ℝ)
    (w z : ℂ) : ℂ :=
  (stripRoot a b z*(z-w))⁻¹

theorem deformationKernel_diff
    {a b : ℝ} {w z : ℂ}
    (hz : z ∈ deformationDomain b w) :
    DifferentiableAt ℂ
      (deformationKernel a b w) z := by

  have hy : z.im ∈ Ioo (-b) b := hz.1
  have hx : z.re < w.re := hz.2

  have hR : stripRoot a b z ≠ 0 := by
    unfold stripRoot
    exact Complex.exp_ne_zero _

  have hw : z-w ≠ 0 := by
    intro H
    have he := sub_eq_zero.mp H
    rw [he] at hx
    exact (lt_irrefl _ hx)

  have hd : DifferentiableAt ℂ
      (fun t : ℂ => t-w) z := by
    fun_prop

  unfold deformationKernel
  exact ((stripRoot_diff hy).mul hd).inv
    (mul_ne_zero hR hw)

/-- A genuine primitive, obtained from
Mathlib's Poincare lemma, not assumed. -/
theorem deformationKernel_primitive
    (a b : ℝ) (w : ℂ) :
    ∃ F : ℂ → ℂ,
      ∀ z ∈ deformationDomain b w,
        HasDerivAt F
          (deformationKernel a b w z) z := by

  have hd : DifferentiableOn ℂ
      (deformationKernel a b w)
      (deformationDomain b w) :=
    fun z hz =>
      (deformationKernel_diff hz).differentiableWithinAt

  obtain ⟨F, hF⟩ :=
    (deformationDomain_convex b w).exists_forall_hasDerivWithinAt hd

  refine ⟨F, fun z hz => ?_⟩

  exact (hF z hz).hasDerivAt
    ((deformationDomain_open b w).mem_nhds hz)

#print axioms positive_root_gap
#print axioms right_strip_root_eq
#print axioms left_strip_root_eq
#print axioms deformationKernel_diff
#print axioms deformationKernel_primitive

end

end Nuttall.DeficitI.BranchCompatibility
