import Nuttall.DeficitIIDirichletDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight

noncomputable section

set_option autoImplicit false

/-- Positive scaling and nonnegative real translation
    preserve the principal logarithm domain. -/
theorem positive_scale_shift_slit
    {w : ℂ} {c r : ℝ}
    (hw : w ∈ Complex.slitPlane)
    (hc : 0 < c) (hr : 0 ≤ r) :
    (c : ℂ) * w + (r : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hw ⊢
  rcases hw with h | h
  · left
    simpa [Complex.mul_re, Complex.add_re] using
      add_pos_of_pos_of_nonneg (mul_pos hc h) hr
  · right
    simpa [Complex.mul_im, Complex.add_im] using
      mul_ne_zero (ne_of_gt hc) h

/-- The actual Gamma ratio is analytic on the
    entire slit plane, not just the right half-plane. -/
theorem gammaRatio_analyticOnNhd_slitPlane :
    AnalyticOnNhd ℂ gammaRatio Complex.slitPlane := by
  refine DifferentiableOn.analyticOnNhd ?_
    Complex.isOpen_slitPlane
  intro v hv

  have hshift :
      v + ((5 / 4 : ℝ) : ℂ) ∈
        Complex.slitPlane := by
    simpa using
      positive_scale_shift_slit
        (c := 1) (r := 5 / 4)
        hv (by norm_num) (by norm_num)

  have hreg : ∀ n : ℕ,
      v + ((5 / 4 : ℝ) : ℂ) ≠ -(n : ℂ) := by
    intro n hn
    rw [hn, Complex.mem_slitPlane_iff] at hshift
    simp at hshift
    exact
      (not_lt_of_ge
        (by positivity : (0 : ℝ) ≤ n)) hshift

  have hA : DifferentiableAt ℂ
      (fun z : ℂ => z + ((5 / 4 : ℝ) : ℂ)) v :=
    by fun_prop

  have hnum :=
    (Complex.differentiableAt_Gamma _ hreg).comp
      v hA

  have hl := Complex.differentiableAt_log hv

  have hE : DifferentiableAt ℂ
      (fun z : ℂ =>
        (z + ((5 / 4 : ℝ) : ℂ) - 1 / 2) *
          Complex.log z - z) v :=
    ((hA.sub_const (1 / 2 : ℂ)).mul hl).sub
      differentiableAt_id

  have hden := hE.cexp.const_mul
    (Real.sqrt (2 * Real.pi) : ℂ)

  have hC :
      (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by positivity [Real.pi_pos])).ne'

  unfold gammaRatio
  exact
    (hnum.div hden
      (mul_ne_zero hC
        (Complex.exp_ne_zero _))).differentiableWithinAt

/-- The two correction factors are analytic
    without any zeta factor or condition Re w > 0. -/
theorem firstMode_factors_analyticAt
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (ratFactor d) w ∧
      AnalyticAt ℂ (gammaFactor d) w := by

  have hlin : AnalyticAt ℂ
      (fun z : ℂ => (d : ℂ) * z) w :=
    by fun_prop

  have hz0 : (d : ℂ) * w ≠ 0 :=
    mul_ne_zero
      (Complex.ofReal_ne_zero.mpr hd.ne')
      (Complex.slitPlane_ne_zero hw)

  have hrat : AnalyticAt ℂ (ratFactor d) w := by
    unfold ratFactor
    exact analyticAt_const.sub (hlin.inv hz0)

  have hv : (d : ℂ) * w / 4 ∈ Complex.slitPlane := by
    rw [show (d : ℂ) * w / 4 =
        ((d / 4 : ℝ) : ℂ) * w + (0 : ℂ) by
          push_cast
          ring]
    exact positive_scale_shift_slit hw
      (by positivity) le_rfl

  have harg : AnalyticAt ℂ
      (fun z : ℂ => (d : ℂ) * z / 4) w :=
    by fun_prop

  have hgam : AnalyticAt ℂ (gammaFactor d) w := by
    change AnalyticAt ℂ (gammaRatio ∘ fun z : ℂ => (d : ℂ) * z / 4) w
    exact (gammaRatio_analyticOnNhd_slitPlane _ hv).comp
      (f := fun z : ℂ => (d : ℂ) * z / 4) harg

  exact ⟨hrat, hgam⟩

/-- Analytic continuation of the literal first mode
    across the imaginary axis, away from the cut. -/
theorem firstModeWeight_analyticOnNhd_slitPlane
    {d : ℝ} (hd : 0 < d)
    (q : ℕ) (ε : ℝ) :
    AnalyticOnNhd ℂ
      (firstModeWeight q d ε) Complex.slitPlane := by
  intro w hw

  obtain ⟨hrat, hgam⟩ :=
    firstMode_factors_analyticAt hd hw

  have hp : AnalyticAt ℂ
      (fun z : ℂ => z ^ (7 / 4 : ℂ)) w :=
    (analyticAt_id : AnalyticAt ℂ
      (fun z : ℂ => z) w).cpow
        analyticAt_const hw

  have hl := (analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) w).clog hw

  have hV :
      AnalyticAt ℂ (physicalMellinPotential ε) w := by
    unfold physicalMellinPotential
    fun_prop

  have hqV : AnalyticAt ℂ
      (fun z : ℂ =>
        (q : ℂ) * physicalMellinPotential ε z) w :=
    analyticAt_const.mul hV

  unfold firstModeWeight firstModePrefactor
  exact ((hp.mul hrat).mul hgam).mul hqV.neg.cexp

/-- Explicit branch of the first-mode prefactor
    logarithm, with no Dirichlet series. -/
def firstModeLog (d : ℝ) (w : ℂ) : ℂ :=
  (7 / 4 : ℂ) * Complex.log w +
    Complex.log (ratFactor d w) +
    Complex.log (gammaFactor d w)

/-- Precise domain of this particular logarithm. -/
def firstModeLogDomain (d : ℝ) : Set ℂ :=
  {w | w ∈ Complex.slitPlane ∧
    ratFactor d w ∈ Complex.slitPlane ∧
    gammaFactor d w ∈ Complex.slitPlane}

theorem firstModeLog_analyticOnNhd
    {d : ℝ} (hd : 0 < d) :
    AnalyticOnNhd ℂ
      (firstModeLog d) (firstModeLogDomain d) := by
  intro w hw
  change w ∈ Complex.slitPlane ∧
    ratFactor d w ∈ Complex.slitPlane ∧
    gammaFactor d w ∈ Complex.slitPlane at hw

  obtain ⟨hs, hA, hG⟩ := hw
  obtain ⟨hrat, hgam⟩ :=
    firstMode_factors_analyticAt hd hs

  unfold firstModeLog
  exact
    ((analyticAt_const.mul
      ((analyticAt_id : AnalyticAt ℂ (fun z : ℂ => z) w).clog hs)).add
        (hrat.clog hA)).add (hgam.clog hG)

/-- Exponentiation recovers the literal first
    prefactor, not the full weight from Part I. -/
theorem exp_firstModeLog
    {d : ℝ} {w : ℂ}
    (hw : w ∈ firstModeLogDomain d) :
    Complex.exp (firstModeLog d w) =
      firstModePrefactor d w := by
  change w ∈ Complex.slitPlane ∧
    ratFactor d w ∈ Complex.slitPlane ∧
    gammaFactor d w ∈ Complex.slitPlane at hw

  obtain ⟨hs, hA, hG⟩ := hw

  have hp :
      Complex.exp ((7 / 4 : ℂ) * Complex.log w) =
        w ^ (7 / 4 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero hs), mul_comm]

  unfold firstModeLog firstModePrefactor
  rw [Complex.exp_add, Complex.exp_add, hp,
    Complex.exp_log (Complex.slitPlane_ne_zero hA),
    Complex.exp_log (Complex.slitPlane_ne_zero hG)]

end
end Nuttall.DeficitII
