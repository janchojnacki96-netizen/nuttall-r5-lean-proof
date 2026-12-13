import Nuttall.DeficitIISzegoHomotopy
import Nuttall.DeficitIActualLeftRealFrameRoot
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.VerticalRoot
open scoped Topology Interval

noncomputable section

theorem tempoCurvedRoot_radicand
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b)) :
    curvedRoot a b χ w ^ 2 = radicand a b w := by
  rw [curvedRoot_square hA hB]
  unfold cartPoint radicand
  simp only [Complex.ofReal_neg, mul_neg]
  linear_combination
    -((b : ℂ) ^ 2) * Complex.I_sq

/-- Extend the verified left-frame sign to the
entire real component left of the actual cut. -/
theorem tempoCurvedRoot_real_left
    {a b x : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hl : χ (-b) = a)
    (hr : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hx : x < χ 0) :
    let T := curvedRoot a b χ (x : ℂ)
    T.im = 0 ∧ T.re < 0 ∧
      T.re ^ 2 = (x - a) ^ 2 + b ^ 2 := by

  let x0 := min x (a - 1)
  let f : ℝ → ℝ :=
    fun y => (curvedRoot a b χ (y : ℂ)).re

  have hx0a : x0 < a :=
    (min_le_right _ _).trans_lt (by linarith)

  have hx0x : x0 ≤ x := min_le_left _ _

  have hoff (y : ℝ) (hy : y ∈ Icc x0 x) :
      (y : ℂ) ∉ curvedCut b χ := by
    intro H
    change (y : ℂ).im ∈ Icc (-b) b ∧
      (y : ℂ).re = χ (y : ℂ).im at H
    simp only [Complex.ofReal_re,
      Complex.ofReal_im] at H
    linarith only [H.2, hy.2, hx]

  have hdata (y : ℝ) (hy : y ∈ Icc x0 x) :
      (curvedRoot a b χ (y : ℂ)).im = 0 ∧
      f y ≠ 0 ∧
      (f y) ^ 2 = (y - a) ^ 2 + b ^ 2 := by

    let T := curvedRoot a b χ (y : ℂ)

    have hA : (y : ℂ) ≠ cartPoint a b := by
      intro H
      have H' := congrArg Complex.im H
      simp only [Complex.ofReal_im,
        cartPoint_im] at H'
      linarith

    have hB : (y : ℂ) ≠ cartPoint a (-b) := by
      intro H
      have H' := congrArg Complex.im H
      simp only [Complex.ofReal_im,
        cartPoint_im] at H'
      linarith

    have hsq :
        T ^ 2 = radicand a b (y : ℂ) :=
      tempoCurvedRoot_radicand hA hB

    have hR := congrArg Complex.re hsq
    have hI := congrArg Complex.im hsq

    simp only [radicand, pow_two,
      Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, mul_zero,
      add_zero, sub_self, zero_add] at hR hI

    have hne : T.re ≠ 0 := by
      intro H
      rw [H] at hR
      nlinarith only [hR, sq_nonneg T.im,
        sq_nonneg (y-a), sq_pos_of_pos hb]

    have hprod : T.re * T.im = 0 := by
      linarith only [hI]

    have him : T.im = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hne

    refine ⟨him, hne, ?_⟩
    change T.re ^ 2 = (y-a)^2 + b^2
    rw [him] at hR
    nlinarith only [hR]

  have hcont : ContinuousOn f (Icc x0 x) := by
    intro y hy

    have ha :=
      curvedRoot_holomorphic
        hb hc hl hr hχ (y : ℂ) (hoff y hy)

    exact (Complex.continuous_re.continuousAt.comp
      (ha.continuousAt.comp
        Complex.continuous_ofReal.continuousAt))
      .continuousWithinAt

  have hf0 : f x0 < 0 :=
    (actual_curvedRoot_real_left_frame_sign
      (χ := χ) hb hx0a).2.1

  have hxneg : f x < 0 := by
    by_contra! hbad

    have hz : (0 : ℝ) ∈ f '' Icc x0 x :=
      isPreconnected_Icc.intermediate_value
        (left_mem_Icc.mpr hx0x)
        (right_mem_Icc.mpr hx0x)
        hcont ⟨hf0.le, hbad⟩

    obtain ⟨y, hy, hy0⟩ := hz
    exact (hdata y hy).2.1 hy0

  have H := hdata x (right_mem_Icc.mpr hx0x)
  exact ⟨H.1, hxneg, H.2.2⟩

def tempoSzegoPole (a u h r : ℝ) : ℝ :=
  a - u / r + h * r

/-- Exact selected root at the homotopy pole.
This includes r=1, where the pole is zero. -/
theorem tempoSzegoPole_root
    {a b u h r : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hl : χ (-b) = a)
    (he : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hmid : 0 < χ 0) :
    curvedRoot a b χ
      (tempoSzegoPole a u h r : ℂ) =
        -((u/r+h*r : ℝ) : ℂ) := by

  let x := tempoSzegoPole a u h r
  let k := u/r+h*r
  let T := curvedRoot a b χ (x : ℂ)

  have hk : 0 < k := by
    dsimp [k]
    positivity

  have hx : x = (r-1)*(u/r+h) := by
    dsimp [x, tempoSzegoPole]
    rw [ha]
    field_simp [hr.ne'] <;> ring

  have hx0 : x ≤ 0 := by
    rw [hx]
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hr1) (by positivity)

  obtain ⟨hi, hneg, hs⟩ :=
    tempoCurvedRoot_real_left
      hb hc hl he hχ (hx0.trans_lt hmid)

  have hk2 :
      (x-a)^2+b^2 = k^2 := by
    dsimp [x, k, tempoSzegoPole]
    rw [hb2]
    field_simp [hr.ne'] <;> ring

  have hprod :
      (T.re+k)*(T.re-k)=0 := by
    change T.re^2 = (x-a)^2+b^2 at hs
    rw [hk2] at hs
    nlinarith only [hs]

  have hne : T.re-k ≠ 0 := by
    have H : T.re-k < 0 := by linarith
    exact H.ne

  have hsum :=
    (mul_eq_zero.mp hprod).resolve_right hne

  apply Complex.ext
  · simp only [Complex.neg_re, Complex.ofReal_re]
    change T.re = -k
    linarith only [hsum]
  · simp only [Complex.neg_im,
      Complex.ofReal_im, neg_zero]
    exact hi

/-- Derive the actual log-domain clearance and
a uniform derivative bound on an extended interval.

No convex logarithm tube around the cut is assumed. -/
theorem tempoSzegoHomotopy_clearance
    {a b u h : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hmid : 0 < χ 0)
    (hc : ContinuousOn χ (Icc (-b) b)) :
    ∃ δ > 0, ∃ C : ℝ,
      (∀ r ∈ Ioo (-δ) (1+δ),
        ∀ y ∈ Icc (-b) b,
          tempoSzegoDen a u h r
            (cartPoint (χ y) y) ∈ slitPlane) ∧
      (∀ r ∈ Ioo (-δ) (1+δ),
        ∀ y ∈ Icc (-b) b,
          ‖tempoSzegoSlope a u h r
            (cartPoint (χ y) y)‖ ≤ C) := by

  let p : ℝ → ℝ :=
    fun r => u+r*(χ 0-a)-h*r^2

  have hp : Continuous p := by
    unfold p
    fun_prop

  have hp_pos (r : ℝ)
      (hr : r ∈ Icc (0 : ℝ) 1) :
      0 < p r := by

    have hid :
        p r = (1-r)*u+r*χ 0+h*r*(1-r) := by
      dsimp [p]
      rw [ha]
      ring

    rw [hid]

    by_cases hr0 : r=0
    · simp [hr0, hu]

    have hrp : 0 < r :=
      lt_of_le_of_ne hr.1 (Ne.symm hr0)

    have h1 := mul_nonneg
      (sub_nonneg.mpr hr.2) hu.le

    have h2 := mul_pos hrp hmid

    have h3 :=
      mul_nonneg (mul_nonneg hh.le hr.1)
        (sub_nonneg.mpr hr.2)

    linarith only [h1,h2,h3]

  have hopen : IsOpen (p ⁻¹' Ioi 0) :=
    isOpen_Ioi.preimage hp

  obtain ⟨η,hη,hthick⟩ :=
    (isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1))
      .exists_thickening_subset_open
        hopen (fun r hr => hp_pos r hr)

  let δ := η/2

  have hδ : 0 < δ := by
    dsimp [δ]
    linarith

  have hpoly (r : ℝ)
      (hr : r ∈ Icc (-δ) (1+δ)) :
      0 < p r := by

    apply hthick
    rw [Metric.mem_thickening_iff]

    by_cases h0 : r < 0
    · refine ⟨0, by norm_num, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg h0]
      dsimp [δ] at hr
      linarith only [hr.1,hη]

    by_cases h1 : 1 < r
    · refine ⟨1, by norm_num, ?_⟩
      rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr h1.le)]
      dsimp [δ] at hr
      linarith only [hr.2,hη]

    · exact ⟨r,⟨le_of_not_gt h0,le_of_not_gt h1⟩,
        by simpa using hη⟩

  have hclear (r : ℝ)
      (hr : r ∈ Icc (-δ) (1+δ))
      (y : ℝ) :
      tempoSzegoDen a u h r
        (cartPoint (χ y) y) ∈ slitPlane := by

    apply Complex.mem_slitPlane_iff.mpr

    by_cases hr0 : r=0
    · left
      simp [tempoSzegoDen,hr0,hu]

    by_cases hy0 : y=0
    · left
      subst y
      simpa [p,tempoSzegoDen,cartPoint,
        pow_two,Complex.mul_re,Complex.mul_im]
        using hpoly r hr

    · right
      have hi :
          (tempoSzegoDen a u h r
            (cartPoint (χ y) y)).im = r*y := by
        simp [tempoSzegoDen,cartPoint,
          pow_two,Complex.mul_re,Complex.mul_im]
      rw [hi]
      exact mul_ne_zero hr0 hy0

  let K : Set (ℝ × ℝ) :=
    Icc (-δ) (1+δ) ×ˢ Icc (-b) b

  let S : ℝ × ℝ → ℂ :=
    fun x => cartPoint (χ x.2) x.2

  have hK : IsCompact K :=
    isCompact_Icc.prod isCompact_Icc

  have hχc :
      ContinuousOn (fun x : ℝ × ℝ => χ x.2) K :=
    hc.comp continuous_snd.continuousOn
      (fun x hx => hx.2)

  have hS : ContinuousOn S K := by
    unfold S cartPoint
    exact
      (Complex.continuous_ofReal.comp_continuousOn hχc).add
        (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn
            continuous_snd.continuousOn))

  have hrc :
      ContinuousOn (fun x : ℝ × ℝ => (x.1 : ℂ)) K :=
    (Complex.continuous_ofReal.comp continuous_fst)
      .continuousOn

  have hDen :
      ContinuousOn
        (fun x => tempoSzegoDen a u h x.1 (S x))
        K := by
    unfold tempoSzegoDen
    exact
      (continuousOn_const.add
        (hrc.mul (hS.sub continuousOn_const))).sub
          (continuousOn_const.mul (hrc.pow 2))

  have hSl :
      ContinuousOn
        (fun x => tempoSzegoSlope a u h x.1 (S x))
        K := by
    unfold tempoSzegoSlope
    exact
      ((hS.sub continuousOn_const).sub
        (continuousOn_const.mul hrc)).div
          hDen
          (fun x hx =>
            Complex.slitPlane_ne_zero
              (hclear x.1 hx.1 x.2))

  obtain ⟨C,hC⟩ := hK.bddAbove_image hSl.norm

  refine ⟨δ,hδ,C,?_,?_⟩
  · intro r hr y hy
    exact hclear r ⟨hr.1.le,hr.2.le⟩ y
  · intro r hr y hy
    exact hC ⟨(r,y),⟨⟨hr.1.le,hr.2.le⟩,hy⟩,rfl⟩

end

end Nuttall.DeficitII
