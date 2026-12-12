import Nuttall.DeficitIPhysicalMomentPrimitive
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI

noncomputable section

set_option autoImplicit false

/-- Principal square root on the slit plane. -/
def slitRootII (w : ℂ) : ℂ :=
  Complex.exp (Complex.log w / 2)

theorem slitRootII_sq {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    slitRootII w ^ 2 = w := by
  unfold slitRootII
  rw [pow_two, ← Complex.exp_add,
    show Complex.log w / 2 +
      Complex.log w / 2 = Complex.log w by ring,
    Complex.exp_log (Complex.slitPlane_ne_zero hw)]

theorem slitRootII_re_pos {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    0 < (slitRootII w).re := by
  have ha : w.arg < Real.pi := by
    apply Complex.arg_lt_pi_iff.mpr
    rcases Complex.mem_slitPlane_iff.mp hw with h | h
    · exact Or.inl h.le
    · exact Or.inr h

  unfold slitRootII

  rw [Complex.exp_re,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.div_ofReal_im, Complex.log_im]

  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo

  exact ⟨by linarith [Complex.neg_pi_lt_arg w],
    by linarith only [ha]⟩

theorem slitRootII_hasDerivAt {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    HasDerivAt slitRootII
      (slitRootII w * (w⁻¹ / 2)) w := by
  exact
    ((Complex.hasDerivAt_log hw).div_const
      (2 : ℂ)).cexp

/-- Squaring maps the open right half-plane
    into the principal logarithm domain. -/
theorem square_mem_slit_of_re_pos
    {z : ℂ} (hz : 0 < z.re) :
    z^2 ∈ Complex.slitPlane := by

  rw [Complex.mem_slitPlane_iff]

  by_cases hi : z.im = 0

  · left
    rw [pow_two, Complex.mul_re, hi]
    simpa using mul_pos hz hz

  · right
    rw [pow_two, Complex.mul_im,
      show z.re*z.im+z.im*z.re =
        2*(z.re*z.im) by ring]
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero hz.ne' hi)

/-- Every compact subset of the slit plane
    admits one common primitive of the given
    holomorphic function.

    The compact carrier need not be convex. -/
theorem slit_primitive_on_compact
    {G : ℂ → ℂ} {S : Set ℂ}
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hS : IsCompact S)
    (hne : S.Nonempty)
    (hSub : S ⊆ Complex.slitPlane) :
    ∃ P : ℂ → ℂ,
      ∀ w ∈ S, HasDerivAt P (G w) w := by

  have hRc : ContinuousOn slitRootII S :=
    fun w hw =>
      (slitRootII_hasDerivAt
        (hSub hw)).continuousAt.continuousWithinAt

  obtain ⟨w₀,hw₀,hmin⟩ :=
    hS.exists_isMinOn hne
      (Complex.continuous_re.comp_continuousOn hRc)

  let l := (slitRootII w₀).re

  have hl : 0 < l :=
    slitRootII_re_pos (hSub hw₀)

  obtain ⟨B,hB⟩ :=
    hS.exists_bound_of_continuousOn hRc

  let M := max l B
  let T := max B 0

  have hlM : l ≤ M := le_max_left _ _
  have hT : 0 ≤ T := le_max_right _ _

  obtain ⟨L,R,hbox,hball⟩ :=
    physicalMoment_box_subset_ball_in_halfPlane
      (c := 0) hl hlM hT

  have hRootBall (w : ℂ) (hw : w ∈ S) :
      slitRootII w ∈ ball (L:ℂ) R := by

    apply hbox

    change
      (slitRootII w).re ∈ Icc l M ∧
      (slitRootII w).im ∈ Icc (-T) T

    refine ⟨⟨hmin hw,?_⟩,?_⟩

    · exact
        (Complex.re_le_norm _).trans
          ((hB w hw).trans (le_max_right _ _))

    · apply abs_le.mp
      exact
        (Complex.abs_im_le_norm _).trans
          ((hB w hw).trans (le_max_left _ _))

  let F (z : ℂ) := 2*z*G (z^2)

  have hF :
      DifferentiableOn ℂ F
        {z : ℂ | 0 < z.re} := by

    intro z hz

    have hz' : 0 < z.re := hz

    have hsq :
        DifferentiableAt ℂ
          (fun v : ℂ => v^2) z := by fun_prop

    have hGsq :
        DifferentiableAt ℂ
          (fun v : ℂ => G (v^2)) z :=
      (hG _ (square_mem_slit_of_re_pos hz')).
        differentiableAt.comp z hsq

    have hlin :
        DifferentiableAt ℂ
          (fun v : ℂ => 2*v) z := by fun_prop

    exact (hlin.mul hGsq).differentiableWithinAt

  obtain ⟨A,hA⟩ :=
    (hF.mono hball).isExactOn_ball

  refine ⟨fun w => A (slitRootII w),?_⟩

  intro w hw

  have hD :=
    (hA _ (hRootBall w hw)).comp
      (h := slitRootII) w
      (slitRootII_hasDerivAt (hSub hw))

  have hsq := slitRootII_sq (hSub hw)

  have hw0 : w ≠ 0 :=
    Complex.slitPlane_ne_zero (hSub hw)

  have hEq :
      F (slitRootII w) *
        (slitRootII w * (w⁻¹/2)) =
          G w := by

    unfold F

    rw [show G (slitRootII w ^ 2) =
      G w by rw [hsq]]

    calc
      _ = slitRootII w ^ 2 * w⁻¹ * G w :=
        by ring
      _ = _ := by
        rw [hsq,mul_inv_cancel₀ hw0,one_mul]

  simpa only [Function.comp_def,hEq] using hD

end
end Nuttall.DeficitII
