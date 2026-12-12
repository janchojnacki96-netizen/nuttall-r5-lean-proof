import Nuttall.DeficitIIAnalyticAverage
import Nuttall.DeficitIISaddleLocalBranch
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology Interval

noncomputable section

abbrev TempoB5Input := Fin 3 → ℂ

def tempoB5Base : TempoB5Input :=
  ![1, 1, 2 * I]

def tempoB5Integral (x : TempoB5Input) : ℂ :=
  ∫ s in (0 : ℝ)..1,
    ((1 - (s : ℂ)) *
      (x 0 + x 1 * (s : ℂ)) +
        (s : ℂ) * x 2)⁻¹

private def d13D0 (s : ℝ) : ℂ :=
  1 - (s : ℂ) ^ 2 + 2 * I * (s : ℂ)

private theorem d13D0_lower (s : ℝ) :
    1 ≤ ‖d13D0 s‖ := by

  have hr : (d13D0 s).re = 1 - s ^ 2 := by
    simp [d13D0, pow_two, Complex.mul_re]

  have hi : (d13D0 s).im = 2 * s := by
    simp [d13D0, pow_two, Complex.mul_im,
      Complex.mul_re]

  have hh :
      ‖d13D0 s‖ ^ 2 = (1 + s ^ 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,
      hr, hi]
    ring

  apply (sq_le_sq₀
    (by norm_num : (0 : ℝ) ≤ 1)
    (norm_nonneg _)).mp

  rw [hh]
  nlinarith only [sq_nonneg s, sq_nonneg (s ^ 2)]

private theorem d13D0_ne (s : ℝ) :
    d13D0 s ≠ 0 :=
  norm_pos_iff.mp
    (zero_lt_one.trans_le (d13D0_lower s))

private def d13Proj (j : Fin 3) :
    TempoB5Input →L[ℂ] ℂ :=
  ContinuousLinearMap.proj j

private theorem d13Proj_norm (j : Fin 3) :
    ‖d13Proj j‖ ≤ 1 := by

  apply ContinuousLinearMap.opNorm_le_bound _
    zero_le_one

  intro x
  simpa [d13Proj] using norm_le_pi_norm x j

/-- A common normalized contraction for the
actual B5 denominator. -/
private def d13L (s : ℝ) :
    TempoB5Input →L[ℂ] ℂ :=
  (3 * d13D0 s)⁻¹ •
    (((1 - (s : ℂ)) • d13Proj 0 +
      ((1 - (s : ℂ)) * (s : ℂ)) • d13Proj 1) +
        (s : ℂ) • d13Proj 2)

private theorem d13L_apply
    (s : ℝ) (x : TempoB5Input) :
    d13L s x =
      (3 * d13D0 s)⁻¹ *
        ((1 - (s : ℂ)) * x 0 +
          ((1 - (s : ℂ)) * (s : ℂ)) * x 1 +
            (s : ℂ) * x 2) := by
  simp [d13L, d13Proj, smul_eq_mul] <;> ring

private theorem d13L_continuous :
    Continuous d13L := by

  have hD : Continuous d13D0 := by
    unfold d13D0
    fun_prop

  have hinv :
      Continuous (fun s : ℝ =>
        (3 * d13D0 s)⁻¹) :=
    (continuous_const.mul hD).inv₀
      (fun s => mul_ne_zero (by norm_num)
        (d13D0_ne s))

  unfold d13L
  exact hinv.smul (by fun_prop)

private theorem d13L_norm
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖d13L s‖ ≤ 1 := by

  have hsC : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    exact hs.2

  have htC : ‖1 - (s : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,
      ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith only [hs.1]

  have htsC :
      ‖(1 - (s : ℂ)) * (s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_mul]
    exact (mul_le_mul htC hsC
      (norm_nonneg _) zero_le_one).trans_eq
        (by ring)

  have hsm (v : ℂ) (hv : ‖v‖ ≤ 1)
      (j : Fin 3) :
      ‖v • d13Proj j‖ ≤ 1 := by

    rw [norm_smul]

    exact (mul_le_mul hv (d13Proj_norm j)
      (norm_nonneg _) zero_le_one).trans_eq
        (by ring)

  have hsum :
      ‖((1 - (s : ℂ)) • d13Proj 0 +
        ((1 - (s : ℂ)) * (s : ℂ)) • d13Proj 1) +
          (s : ℂ) • d13Proj 2‖ ≤ 3 := by

    have h1 := hsm _ htC 0
    have h2 := hsm _ htsC 1
    have h3 := hsm _ hsC 2

    have ht := norm_add_le
      ((1 - (s : ℂ)) • d13Proj 0)
      (((1 - (s : ℂ)) * (s : ℂ)) • d13Proj 1)

    have ht' := norm_add_le
      ((1 - (s : ℂ)) • d13Proj 0 +
        ((1 - (s : ℂ)) * (s : ℂ)) • d13Proj 1)
      ((s : ℂ) • d13Proj 2)

    linarith only [h1, h2, h3, ht, ht']

  have hinv :
      ‖(3 * d13D0 s)⁻¹‖ ≤ 1 / 3 := by

    rw [norm_inv, Complex.norm_mul,
      show ‖(3 : ℂ)‖ = 3 by norm_num,
      ← one_div]

    apply div_le_div_of_nonneg_left
      zero_le_one (by norm_num)

    linarith only [d13D0_lower s]

  rw [d13L, norm_smul]

  calc
    _ ≤ (1 / 3 : ℝ) * 3 :=
      mul_le_mul hinv hsum
        (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- Joint complex analyticity of the literal
rational integral from B5.

No restriction on the sign of a is imposed. -/
theorem tempoB5_integral_joint_analytic :
    AnalyticAt ℂ tempoB5Integral tempoB5Base := by

  have hf :
      AnalyticAt ℂ (fun z : ℂ => (1 + z)⁻¹) 0 :=
    (analyticAt_const.add analyticAt_id).inv
      (by norm_num)

  have hD : Continuous d13D0 := by
    unfold d13D0
    fun_prop

  have hω :
      Continuous (fun s => (d13D0 s)⁻¹) :=
    hD.inv₀ d13D0_ne

  have hωn (s : ℝ) :
      ‖(d13D0 s)⁻¹‖ ≤ 1 := by

    rw [norm_inv, ← one_div]

    exact (div_le_one
      (zero_lt_one.trans_le
        (d13D0_lower s))).mpr
          (d13D0_lower s)

  have havg :=
    analyticAt_interval_linear_average
      (fun z : ℂ => (1 + z)⁻¹)
      (0 : TempoB5Input) (0 : ℂ)
      d13L (fun s => (d13D0 s)⁻¹)
      hf d13L_continuous.continuousOn
      hω.continuousOn
      (fun _ hs => d13L_norm hs)
      (fun s _ => hωn s)

  let G (x : TempoB5Input) : ℂ :=
    ∫ s in (0 : ℝ)..1,
      (d13D0 s)⁻¹ *
        (1 + d13L s x)⁻¹

  have hG : AnalyticAt ℂ G 0 := by
    simpa [G, smul_eq_mul] using havg

  let T (x : TempoB5Input) : TempoB5Input :=
    (3 : ℂ) • (x - tempoB5Base)

  have hT :
      AnalyticAt ℂ T tempoB5Base := by
    have hi : AnalyticAt ℂ (fun x : TempoB5Input => x) tempoB5Base := analyticAt_id
    have hc : AnalyticAt ℂ (fun _ : TempoB5Input => tempoB5Base) tempoB5Base := analyticAt_const
    exact (hi.sub hc).const_smul (c := (3 : ℂ))

  have hT0 : T tempoB5Base = 0 := by
    simp [T]

  have hGT :
      AnalyticAt ℂ (fun x => G (T x))
        tempoB5Base := by
    have hG' : AnalyticAt ℂ G (T tempoB5Base) := hT0.symm ▸ hG
    exact hG'.comp hT

  apply hGT.congr

  filter_upwards with x

  unfold G tempoB5Integral

  apply intervalIntegral.integral_congr

  intro s hs

  let D : ℂ :=
    (1 - (s : ℂ)) *
      (x 0 + x 1 * (s : ℂ)) +
        (s : ℂ) * x 2

  have hD' :
      1 + d13L s (T x) = D / d13D0 s := by

    rw [d13L_apply]

    dsimp only [T, D]
    have hc (j : Fin 3) : (((3 : ℂ) • (x - tempoB5Base)) : TempoB5Input) j =
        3 * (x j - tempoB5Base j) := rfl
    rw [hc 0, hc 1, hc 2]
    norm_num [tempoB5Base]
    field_simp [d13D0_ne s] <;> unfold d13D0 <;> ring

  change
    (d13D0 s)⁻¹ *
      (1 + d13L s (T x))⁻¹ = D⁻¹

  rw [hD', div_eq_mul_inv, mul_inv_rev, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ (d13D0_ne s),
    one_mul]

end

end Nuttall.DeficitII
