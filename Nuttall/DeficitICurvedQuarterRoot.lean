import Nuttall.DeficitITruncatedDeformation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitI.CurvedQuarterRoot

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

def cutRatio (a b : ℝ) (w : ℂ) : ℂ :=
  (w-cartPoint a b)/(w-cartPoint a (-b))

def principalQuarter (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z/4)

def bridgeQuarter (z : ℂ) : ℂ :=
  Complex.exp
    ((Complex.log (-z)+(Real.pi:ℂ)*Complex.I)/4)

/-- The principal logarithm representation
is the principal complex fourth power. -/
theorem principalQuarter_eq_cpow
    {z : ℂ} (hz : z ≠ 0) :
    principalQuarter z = z^(1/4:ℂ) := by
  rw [Complex.cpow_def_of_ne_zero hz]
  unfold principalQuarter
  congr 1
  ring

/-- Exact branch agreement on the left
of the original vertical slit. -/
theorem bridgeQuarter_upper
    {z : ℂ} (hz : 0 < z.im) :
    bridgeQuarter z = principalQuarter z := by

  have H :
      Complex.log (-z)+(Real.pi:ℂ)*Complex.I =
        Complex.log z := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.mul_re]
    · simp [Complex.log_im, Complex.mul_im,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

  unfold bridgeQuarter principalQuarter
  rw [H]

/-- Crossing the old slit adds 2πi
to the continued logarithm. -/
theorem bridgeQuarter_lower
    {z : ℂ} (hz : z.im < 0) :
    bridgeQuarter z =
      Complex.I*principalQuarter z := by

  have H :
      Complex.log (-z)+(Real.pi:ℂ)*Complex.I =
        Complex.log z+2*(Real.pi:ℂ)*Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re, Complex.mul_re]
    · simp [Complex.log_im, Complex.mul_im,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
      <;> ring

  unfold bridgeQuarter principalQuarter

  rw [H,
    show (Complex.log z+
        2*(Real.pi:ℂ)*Complex.I)/4 =
      (Real.pi:ℂ)/2*Complex.I+
        Complex.log z/4 by ring,
    Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]

theorem principalQuarter_fourth
    {z : ℂ} (hz : z ≠ 0) :
    principalQuarter z ^ 4 = z := by
  unfold principalQuarter
  rw [← Complex.exp_nat_mul _ 4,
    show ((4:ℕ):ℂ)*(Complex.log z/4) =
      Complex.log z by ring,
    Complex.exp_log hz]

theorem bridgeQuarter_fourth
    {z : ℂ} (hz : z ≠ 0) :
    bridgeQuarter z ^ 4 = z := by
  unfold bridgeQuarter
  rw [← Complex.exp_nat_mul _ 4,
    show ((4:ℕ):ℂ)*
      ((Complex.log (-z)+(Real.pi:ℂ)*Complex.I)/4) =
      Complex.log (-z)+(Real.pi:ℂ)*Complex.I
      by ring,
    Complex.exp_add,
    Complex.exp_log (neg_ne_zero.mpr hz),
    Complex.exp_pi_mul_I]
  ring

/-! Geometry of the ratio. -/

theorem cutRatio_im (a b : ℝ) (w : ℂ) :
    (cutRatio a b w).im =
      2*b*(a-w.re) /
        Complex.normSq (w-cartPoint a (-b)) := by
  unfold cutRatio
  rw [Complex.div_im]
  simp only [Complex.sub_re, Complex.sub_im,
    cartPoint_re, cartPoint_im]
  ring

theorem cutRatio_re_on_vertical
    {a b : ℝ} {w : ℂ}
    (hx : w.re = a) :
    (cutRatio a b w).re =
      (w.im-b)*(w.im+b) /
        Complex.normSq (w-cartPoint a (-b)) := by
  unfold cutRatio
  rw [Complex.div_re]
  simp [Complex.sub_re, Complex.sub_im, hx]

private theorem lower_endpoint_ne
    {a b : ℝ} {w : ℂ}
    (hy : -b < w.im) :
    w-cartPoint a (-b) ≠ 0 := by
  intro H
  have H' := congrArg Complex.im H
  simp [Complex.sub_im] at H'
  linarith

theorem cutRatio_im_left
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hy : -b < w.im)
    (hx : w.re < a) :
    0 < (cutRatio a b w).im := by
  rw [cutRatio_im]
  exact div_pos
    (mul_pos (by positivity)
      (sub_pos.mpr hx))
    (Complex.normSq_pos.mpr
      (lower_endpoint_ne hy))

theorem cutRatio_im_right
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hy : -b < w.im)
    (hx : a < w.re) :
    (cutRatio a b w).im < 0 := by
  rw [cutRatio_im]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg
      (by positivity)
      (sub_neg.mpr hx))
    (Complex.normSq_pos.mpr
      (lower_endpoint_ne hy))

theorem cutRatio_vertical_negative
    {a b : ℝ} {w : ℂ}
    (hx : w.re = a)
    (hy : w.im ∈ Ioo (-b) b) :
    (cutRatio a b w).re < 0 := by
  rw [cutRatio_re_on_vertical hx]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos
      (sub_neg.mpr hy.2)
      (by linarith [hy.1]))
    (Complex.normSq_pos.mpr
      (lower_endpoint_ne hy.1))

/-! The two analytic patches. -/

def oldSlit (a b : ℝ) : Set ℂ :=
  {w | w.re = a ∧ w.im ∈ Ioo (-b) b}

def betweenCuts (a b : ℝ)
    (χ : ℝ → ℝ) : Set ℂ :=
  {w | w.im ∈ Ioo (-b) b ∧
    a < w.re ∧ w.re < χ w.im}

def leftPatch (b : ℝ)
    (χ : ℝ → ℝ) : Set ℂ :=
  {w | w.im ∈ Ioo (-b) b ∧
    w.re < χ w.im}

def rightPatch (a b : ℝ)
    (χ : ℝ → ℝ) : Set ℂ :=
  {w | w.im ∈ Ioo (-b) b ∧
    a < w.re ∧ χ w.im < w.re}

/-- The bridge patch includes both sides
of the artificial old slit. -/
def curvedGamma (a b : ℝ)
    (χ : ℝ → ℝ) (w : ℂ) : ℂ := by
  classical
  exact if w ∈ leftPatch b χ then
    bridgeQuarter (cutRatio a b w)
  else
    principalQuarter (cutRatio a b w)

theorem gamma_on_J
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hJ : w ∈ oldSlit a b)
    (hχ : a < χ w.im) :
    curvedGamma a b χ w =
      bridgeQuarter (cutRatio a b w) := by
  classical
  have H : w ∈ leftPatch b χ := by
    refine ⟨hJ.2,?_⟩
    rw [hJ.1]
    exact hχ
  simp [curvedGamma,H]

theorem gamma_between_cuts
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hU : w ∈ betweenCuts a b χ) :
    curvedGamma a b χ w =
      Complex.I*principalQuarter
        (cutRatio a b w) := by
  classical
  have H : w ∈ leftPatch b χ :=
    ⟨hU.1,hU.2.2⟩
  rw [curvedGamma,if_pos H]
  exact bridgeQuarter_lower
    (cutRatio_im_right hb hU.1.1 hU.2.1)

theorem gamma_outside_cuts
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hJ : w ∉ oldSlit a b)
    (hU : w ∉ betweenCuts a b χ) :
    curvedGamma a b χ w =
      principalQuarter (cutRatio a b w) := by
  classical
  by_cases H : w ∈ leftPatch b χ
  · have hx : w.re < a := by
      by_contra! H'
      rcases eq_or_lt_of_le H' with E | E
      · exact hJ ⟨E.symm,H.1⟩
      · exact hU ⟨H.1,E,H.2⟩
    rw [curvedGamma,if_pos H]
    exact bridgeQuarter_upper
      (cutRatio_im_left hb H.1.1 hx)
  · simp [curvedGamma,H]

theorem curvedGamma_fourth
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b)) :
    curvedGamma a b χ w ^ 4 =
      cutRatio a b w := by
  classical
  have hz : cutRatio a b w ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hA)
      (sub_ne_zero.mpr hB)
  unfold curvedGamma
  split_ifs
  · exact bridgeQuarter_fourth hz
  · exact principalQuarter_fourth hz

theorem curvedGamma_ne_zero
    (a b : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    curvedGamma a b χ w ≠ 0 := by
  classical
  unfold curvedGamma
  split_ifs <;>
    exact Complex.exp_ne_zero _

/-! Local analytic gluing. -/

private theorem cutRatio_diff
    {a b : ℝ} {w : ℂ}
    (hB : w-cartPoint a (-b) ≠ 0) :
    DifferentiableAt ℂ (cutRatio a b) w := by
  unfold cutRatio
  fun_prop (disch := assumption)

private theorem principal_comp_diff
    {a b : ℝ} {w : ℂ}
    (hB : w-cartPoint a (-b) ≠ 0)
    (hs : cutRatio a b w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ
      (fun z => principalQuarter
        (cutRatio a b z)) w := by
  have H :=
    (Complex.differentiableAt_log hs).comp w
      (cutRatio_diff hB)
  exact Complex.differentiableAt_exp.comp w
    (H.div_const (4:ℂ))

private theorem bridge_comp_diff
    {a b : ℝ} {w : ℂ}
    (hB : w-cartPoint a (-b) ≠ 0)
    (hs : -cutRatio a b w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ
      (fun z => bridgeQuarter
        (cutRatio a b z)) w := by
  have H :=
    (Complex.differentiableAt_log hs).comp w
      ((cutRatio_diff hB).neg)
  exact Complex.differentiableAt_exp.comp w
    ((H.add_const
      ((Real.pi:ℂ)*Complex.I)).div_const (4:ℂ))

/-- The bridge is differentiable at every
interior point of the old slit, and agrees
with gamma on an actual neighborhood. -/
theorem curvedGamma_glue_J
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hJ : w ∈ oldSlit a b)
    (hχ : a < χ w.im)
    (hc : ContinuousAt χ w.im) :
    (curvedGamma a b χ
      =ᶠ[𝓝 w]
        (fun z => bridgeQuarter
          (cutRatio a b z))) ∧
    DifferentiableAt ℂ
      (curvedGamma a b χ) w := by

  classical

  have hgap : w.re < χ w.im := by
    rw [hJ.1]
    exact hχ

  have hY :
      ∀ᶠ z in 𝓝 w,
        z.im ∈ Ioo (-b) b :=
    Complex.continuous_im.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hJ.2)

  have hX :
      ∀ᶠ z in 𝓝 w,
        z.re < χ z.im :=
    Complex.continuous_re.continuousAt.eventually_lt
        (hc.comp
          Complex.continuous_im.continuousAt)
        hgap

  have he :
      curvedGamma a b χ =ᶠ[𝓝 w]
        (fun z => bridgeQuarter
          (cutRatio a b z)) := by
    filter_upwards [hY,hX] with z hzY hzX
    have H : z ∈ leftPatch b χ :=
      ⟨hzY,hzX⟩
    simp [curvedGamma,H]

  have hs : -cutRatio a b w ∈
      Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.neg_re]
    exact neg_pos.mpr
      (cutRatio_vertical_negative
        hJ.1 hJ.2)

  exact ⟨he,
    (bridge_comp_diff
      (lower_endpoint_ne hJ.2.1) hs).congr_of_eventuallyEq he⟩

/-- Regular principal patch.
Its neighborhood condition is geometric. -/
theorem curvedGamma_diff_principal
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hB : w-cartPoint a (-b) ≠ 0)
    (hs : cutRatio a b w ∈ Complex.slitPlane)
    (hpatch :
      ∀ᶠ z in 𝓝 w, z ∉ leftPatch b χ) :
    DifferentiableAt ℂ
      (curvedGamma a b χ) w := by
  classical
  apply (principal_comp_diff hB hs).congr_of_eventuallyEq
  filter_upwards [hpatch] with z hz
  simp [curvedGamma,hz]

/-! Boundary values on the curved cut. -/

/-- The two horizontal approaches are
on the correct sides of the upward graph. -/
theorem horizontal_sides
    {a b y t : ℝ} {χ : ℝ → ℝ}
    (hy : y ∈ Ioo (-b) b)
    (ht : 0 < t)
    (htgap : t < χ y-a) :
    cartPoint (χ y-t) y ∈
      betweenCuts a b χ ∧
    cartPoint (χ y+t) y ∈
      rightPatch a b χ := by
  constructor
  · change
      (cartPoint (χ y-t) y).im ∈ Ioo (-b) b ∧
      a < (cartPoint (χ y-t) y).re ∧
      (cartPoint (χ y-t) y).re <
        χ (cartPoint (χ y-t) y).im
    simp only [cartPoint_re,cartPoint_im]
    exact ⟨hy,by linarith,by linarith⟩
  · change
      (cartPoint (χ y+t) y).im ∈ Ioo (-b) b ∧
      a < (cartPoint (χ y+t) y).re ∧
      χ (cartPoint (χ y+t) y).im <
        (cartPoint (χ y+t) y).re
    simp only [cartPoint_re,cartPoint_im]
    exact ⟨hy,by linarith,by linarith⟩

/-- The left trace is i times the right trace.
The left trace is the plus trace for the
upward-oriented graph. -/
theorem curvedGamma_traces
    {a b y : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hy : y ∈ Ioo (-b) b)
    (hχ : a < χ y) :

    let k := cartPoint (χ y) y
    let gm := principalQuarter (cutRatio a b k)
    let gp := Complex.I*gm

    gm ≠ 0 ∧ gp = Complex.I*gm ∧

    Tendsto (curvedGamma a b χ)
      (𝓝[betweenCuts a b χ] k) (𝓝 gp) ∧

    Tendsto (curvedGamma a b χ)
      (𝓝[rightPatch a b χ] k) (𝓝 gm) := by

  classical
  intro k gm gp

  have hkY : -b < k.im := by
    simpa [k] using hy.1

  have hkX : a < k.re := by
    simpa [k] using hχ

  have hs :
      cutRatio a b k ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr
        (cutRatio_im_right hb hkY hkX).ne)

  have hc : ContinuousAt
      (fun z => principalQuarter
        (cutRatio a b z)) k :=
    (principal_comp_diff
      (lower_endpoint_ne hkY) hs).continuousAt

  refine ⟨Complex.exp_ne_zero _,rfl,?_,?_⟩

  · have H :=
      (continuousAt_const.mul hc :
        ContinuousAt
          (fun z =>
            Complex.I*principalQuarter
              (cutRatio a b z)) k)

    apply (H.tendsto.mono_left
      nhdsWithin_le_nhds).congr'

    filter_upwards [self_mem_nhdsWithin]
      with z hz

    exact (gamma_between_cuts hb hz).symm

  · apply (hc.tendsto.mono_left
      nhdsWithin_le_nhds).congr'

    filter_upwards [self_mem_nhdsWithin]
      with z hz

    have H : z ∉ leftPatch b χ := by
      intro H'
      exact (not_lt_of_ge hz.2.2.le) H'.2

    simp [curvedGamma,H]

/-- For an upward tangent χ'(y)+i,
a leftward horizontal displacement
has positive oriented determinant. -/
theorem upward_left_side
    (d t : ℝ) :
    ((d:ℂ)+Complex.I).re*((-t:ℝ):ℂ).im -
      ((d:ℂ)+Complex.I).im*((-t:ℝ):ℂ).re =
      t := by
  simp

theorem upward_right_side
    (d t : ℝ) :
    ((d:ℂ)+Complex.I).re*(t:ℂ).im -
      ((d:ℂ)+Complex.I).im*(t:ℂ).re =
      -t := by
  simp

#print axioms bridgeQuarter_upper
#print axioms bridgeQuarter_lower
#print axioms curvedGamma_fourth
#print axioms gamma_between_cuts
#print axioms gamma_outside_cuts
#print axioms curvedGamma_glue_J
#print axioms curvedGamma_traces
#print axioms upward_left_side
#print axioms upward_right_side

end

end Nuttall.DeficitI.CurvedQuarterRoot

