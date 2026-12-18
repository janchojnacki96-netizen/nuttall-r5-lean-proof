import Nuttall.DeficitIOuterWeight
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Liouville

namespace Nuttall.DeficitI.OuterLog

open Complex Set Metric
open Nuttall.DeficitI.OuterWeight

noncomputable section

def ratFactor (d : ℝ) (w : ℂ) : ℂ :=
  1 - ((d : ℂ) * w)⁻¹

def zetaFactor (d : ℝ) (w : ℂ) : ℂ :=
  riemannZeta ((1 + (d : ℂ) * w) / 2)

def gammaFactor (d : ℝ) (w : ℂ) : ℂ :=
  gammaRatio ((d : ℂ) * w / 4)

def correctionLog (d : ℝ) (w : ℂ) : ℂ :=
  Complex.log (ratFactor d w) +
    Complex.log (zetaFactor d w) +
    Complex.log (gammaFactor d w)

def weightLog (d : ℝ) (w : ℂ) : ℂ :=
  (7 / 4 : ℂ) * Complex.log w +
    correctionLog d w

private theorem scaled_re (d : ℝ) (w : ℂ) :
    ((d : ℂ) * w).re = d * w.re := by
  simp [Complex.mul_re]

private theorem slit_of_close {v : ℂ}
    (h : ‖v - 1‖ ≤ 1/2) :
    v ∈ Complex.slitPlane := by
  have H := Complex.mem_slitPlane_of_norm_lt_one
    (show ‖v - 1‖ < 1 by linarith)
  rw [show (1 : ℂ) + (v - 1) = v by ring] at H
  exact H

theorem physical_factor_data
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    w ∈ Complex.slitPlane ∧
    ‖ratFactor d w - 1‖ ≤ 1/2 ∧
    ‖zetaFactor d w - 1‖ ≤ 1/2 ∧
    ‖gammaFactor d w - 1‖ ≤ 1/2 := by
  have hz : 128 ≤ ((d : ℂ) * w).re := by
    rw [scaled_re]
    exact hw

  have hn : 128 ≤ ‖(d : ℂ) * w‖ :=
    hz.trans (Complex.re_le_norm _)

  have hp : 0 < w.re := by
    by_contra! H
    have H' := mul_nonpos_of_nonneg_of_nonpos
      hd.le H
    linarith

  have hr : ‖ratFactor d w - 1‖ ≤ 1/2 := by
    unfold ratFactor
    rw [show
      1 - ((d : ℂ) * w)⁻¹ - 1 =
        -((d : ℂ) * w)⁻¹ by ring,
      norm_neg, norm_inv, ← one_div]
    exact (div_le_iff₀
      (show 0 < ‖(d : ℂ) * w‖ by linarith)).2
      (by linarith)

  obtain ⟨hZ, hG⟩ := scaled_factors_close hz
  exact ⟨Complex.mem_slitPlane_iff.mpr
    (Or.inl hp), hr, hZ, hG⟩

/-- Exact exponentiation, without log of a product. -/
theorem exp_weightLog {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    Complex.exp (weightLog d w) =
      w ^ (7 / 4 : ℂ) *
        ratFactor d w *
        zetaFactor d w *
        gammaFactor d w := by
  obtain ⟨hs, hA, hZ, hG⟩ :=
    physical_factor_data hd hw

  have he :
      Complex.exp ((7 / 4 : ℂ) * Complex.log w) =
        w ^ (7 / 4 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero
      (Complex.slitPlane_ne_zero hs), mul_comm]

  simp only [weightLog, correctionLog,
    Complex.exp_add, he,
    Complex.exp_log
      (Complex.slitPlane_ne_zero (slit_of_close hA)),
    Complex.exp_log
      (Complex.slitPlane_ne_zero (slit_of_close hZ)),
    Complex.exp_log
      (Complex.slitPlane_ne_zero (slit_of_close hG))]
  <;> ring

private theorem gammaRatio_diff {v : ℂ}
    (hv : 0 < v.re) :
    DifferentiableAt ℂ gammaRatio v := by
  have hreg : ∀ n : ℕ,
      v + ((5/4 : ℝ) : ℂ) ≠ -(n : ℂ) := by
    intro n e
    have H := congrArg Complex.re e
    simp only [Complex.add_re, Complex.ofReal_re,
      Complex.neg_re, Complex.natCast_re] at H
    linarith [(show (0 : ℝ) ≤ n by positivity)]

  have hA : DifferentiableAt ℂ
      (fun t : ℂ => t + ((5/4 : ℝ) : ℂ)) v :=
    by fun_prop

  have hnum :=
    (Complex.differentiableAt_Gamma _ hreg).comp
      v hA

  have hl := Complex.differentiableAt_log
    (Complex.mem_slitPlane_iff.mpr (Or.inl hv))

  have hE : DifferentiableAt ℂ
      (fun t : ℂ =>
        (t + ((5/4 : ℝ) : ℂ) - 1/2) *
          Complex.log t - t) v :=
    ((hA.sub_const (1/2 : ℂ)).mul hl).sub
      differentiableAt_id

  have hden := hE.cexp.const_mul
    (Real.sqrt (2 * Real.pi) : ℂ)

  have hC : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by positivity [Real.pi_pos])).ne'

  unfold gammaRatio
  exact hnum.div hden
    (mul_ne_zero hC (Complex.exp_ne_zero _))

theorem correctionLog_diff {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    DifferentiableAt ℂ (correctionLog d) w := by
  obtain ⟨hs, hA, hZ, hG⟩ :=
    physical_factor_data hd hw

  have hz0 : (d : ℂ) * w ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne')
      (Complex.slitPlane_ne_zero hs)

  have hlin : DifferentiableAt ℂ
      (fun t : ℂ => (d : ℂ) * t) w :=
    by fun_prop

  have hrat : DifferentiableAt ℂ
      (ratFactor d) w :=
    (hlin.inv hz0).const_sub 1

  have hsre :
      ((1 + (d : ℂ) * w) / 2).re =
        (1 + d * w.re) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp [scaled_re]

  have hzne : (1 + (d : ℂ) * w) / 2 ≠ 1 := by
    intro e
    have H := congrArg Complex.re e
    rw [hsre, Complex.one_re] at H
    linarith

  have hzet : DifferentiableAt ℂ
      (zetaFactor d) w := by
    unfold zetaFactor
    exact (differentiableAt_riemannZeta hzne).comp
      w (by fun_prop)

  have hv : 0 < ((d : ℂ) * w / 4).re := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re, scaled_re]
    linarith

  have hgam : DifferentiableAt ℂ
      (gammaFactor d) w := by
    unfold gammaFactor
    have harg : DifferentiableAt ℂ (fun z : ℂ => (d : ℂ) * z / 4) w := by fun_prop
    exact (gammaRatio_diff hv).comp w harg

  have h1 :=
    (Complex.differentiableAt_log
      (slit_of_close hA)).comp w hrat
  have h2 :=
    (Complex.differentiableAt_log
      (slit_of_close hZ)).comp w hzet
  have h3 :=
    (Complex.differentiableAt_log
      (slit_of_close hG)).comp w hgam

  exact (h1.add h2).add h3

theorem weightLog_hasDerivAt
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    HasDerivAt (weightLog d)
      ((7/4 : ℂ) * w⁻¹ +
        deriv (correctionLog d) w) w := by
  have hs := (physical_factor_data hd hw).1
  exact ((Complex.hasDerivAt_log hs).const_mul
    (7/4 : ℂ)).add
    (correctionLog_diff hd hw).hasDerivAt

private theorem log_near_one {v : ℂ}
    (hv : ‖v - 1‖ ≤ 1/2) :
    ‖Complex.log v‖ ≤
      (3/2 : ℝ) * ‖v - 1‖ := by
  have H := Complex.norm_log_one_add_half_le_self hv
  rw [show (1 : ℂ) + (v - 1) = v by ring] at H
  exact H

theorem correctionLog_norm_le
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 128 ≤ d * w.re) :
    ‖correctionLog d w‖ ≤ (3/2 : ℝ) *
      (‖ratFactor d w - 1‖ +
        ‖zetaFactor d w - 1‖ +
        ‖gammaFactor d w - 1‖) := by
  obtain ⟨_, hA, hZ, hG⟩ :=
    physical_factor_data hd hw
  unfold correctionLog
  have H1 := norm_add_le
    (Complex.log (ratFactor d w))
    (Complex.log (zetaFactor d w))
  have H2 := norm_add_le
    (Complex.log (ratFactor d w) +
      Complex.log (zetaFactor d w))
    (Complex.log (gammaFactor d w))
  linarith [log_near_one hA,
    log_near_one hZ, log_near_one hG]

/-- Every point of the actual covering disk
remains in the controlled Mellin half-plane. -/
theorem covering_disk_large
    {d r : ℝ} {w v : ℂ}
    (hd : 0 < d)
    (hmargin : 128 ≤ d * (w.re - r))
    (hv : v ∈ closedBall w r) :
    128 ≤ d * v.re := by
  have H : ‖v - w‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm]
      using hv
  have Hre : w.re - v.re ≤ r := calc
    _ = (w - v).re := by simp
    _ ≤ ‖w - v‖ := Complex.re_le_norm _
    _ = ‖v - w‖ := norm_sub_rev _ _
    _ ≤ r := H
  exact hmargin.trans
    (mul_le_mul_of_nonneg_left
      (by linarith) hd.le)

/-- Cauchy's estimate applies only to the
small correction, not the leading logarithm. -/
theorem weightLog_deriv_le
    {d r E : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hr : 0 < r)
    (hmargin : 128 ≤ d * (w.re - r))
    (hE : ∀ v ∈ sphere w r,
      ‖ratFactor d v - 1‖ +
        ‖zetaFactor d v - 1‖ +
        ‖gammaFactor d v - 1‖ ≤ E) :
    ‖deriv (weightLog d) w‖ ≤
      (7/4 : ℝ) / ‖w‖ +
        (3/2 : ℝ) * E / r := by
  have hw : 128 ≤ d * w.re :=
    hmargin.trans
      (mul_le_mul_of_nonneg_left
        (by linarith) hd.le)

  have hdiff : DifferentiableOn ℂ
      (correctionLog d) (closedBall w r) := by
    intro v hv
    exact (correctionLog_diff hd
      (covering_disk_large hd hmargin hv)).differentiableWithinAt

  have hb : ∀ v ∈ sphere w r,
      ‖correctionLog d v‖ ≤ (3/2 : ℝ) * E := by
    intro v hv
    have H := covering_disk_large hd hmargin
      (sphere_subset_closedBall hv)
    exact (correctionLog_norm_le hd H).trans
      (mul_le_mul_of_nonneg_left
        (hE v hv) (by norm_num))

  have HC :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      1 hr (hdiff.diffContOnCl_ball subset_rfl) hb

  have HC' :
      ‖deriv (correctionLog d) w‖ ≤
        (3/2 : ℝ) * E / r := by
    simpa [iteratedDeriv_one] using HC

  rw [(weightLog_hasDerivAt hd hw).deriv]

  refine (norm_add_le _ _).trans ?_

  have hnorm : ‖(7/4 : ℂ)‖ = (7/4 : ℝ) := by
    rw [show (7/4 : ℂ) =
      ((7/4 : ℝ) : ℂ) by norm_num]
    exact Complex.norm_of_nonneg (by norm_num)

  rw [norm_mul, hnorm, norm_inv, ← div_eq_mul_inv]
  exact add_le_add_right HC' _

#print axioms exp_weightLog
#print axioms correctionLog_diff
#print axioms weightLog_hasDerivAt
#print axioms covering_disk_large
#print axioms weightLog_deriv_le

end

end Nuttall.DeficitI.OuterLog
