import Nuttall.DeficitIAiryPrefactorJumps
import Nuttall.DeficitIAiryPrefactorRemovable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

/-- Polar powers have an angle-independent norm.
Both traces at the negative ray are included. -/
theorem d7PolarPower_norm
    (r θ α : ℝ) (hr : 0 ≤ r) :
    ‖d7PolarPower r θ α‖ = r^α := by

  rw [d7PolarPower, norm_mul, d7Phase_norm,
    mul_one,
    Complex.norm_of_nonneg
      (Real.rpow_nonneg hr α)]

theorem d7Scale_norm :
    ‖d7Scale‖ = 1 / Real.sqrt 2 := by

  rw [d7Scale, norm_div, norm_one,
    Complex.norm_of_nonneg
      (Real.sqrt_nonneg 2)]

/-- Both rows of B₀⁻¹ have exactly the same
absolute row sum. -/
theorem d7B0Inverse_row_sum
    (z : ℂ) (θ : ℝ) (i : Fin 2) :

    (∑ j : Fin 2, ‖d7B0Inverse z θ i j‖) =
      (‖z‖^(1/4 : ℝ) +
        ‖z‖^(-(1/4 : ℝ))) / Real.sqrt 2 := by

  have hP (α : ℝ) :
      ‖d7PolarPower ‖z‖ θ α‖ = ‖z‖^α :=
    d7PolarPower_norm
      ‖z‖ θ α (norm_nonneg z)

  rw [Fin.sum_univ_two]

  unfold d7B0Inverse d7LeftInverse

  simp only [Matrix.mul_diagonal]

  fin_cases i <;>
    simp [d7ConstantInverse,
      norm_mul, d7Scale_norm, hP] <;> ring

/-- Exact maximum absolute row-sum norm.
No estimate of the angle is required. -/
theorem d7B0Inverse_norm
    (z : ℂ) (θ : ℝ) :

    ‖d7B0Inverse z θ‖ =
      (‖z‖^(1/4 : ℝ) +
        ‖z‖^(-(1/4 : ℝ))) / Real.sqrt 2 := by

  let k : NNReal :=
    ⟨(‖z‖^(1/4 : ℝ) +
       ‖z‖^(-(1/4 : ℝ))) / Real.sqrt 2,
      by positivity⟩

  have hrow (i : Fin 2) :
      (∑ j : Fin 2,
        ‖d7B0Inverse z θ i j‖₊) = k := by

    apply Subtype.ext
    change ((∑ j : Fin 2, ‖d7B0Inverse z θ i j‖₊ : NNReal) : ℝ) = _
    rw [NNReal.coe_sum]

    exact d7B0Inverse_row_sum z θ i

  have hsup :
      (Finset.univ.sup
        (fun i : Fin 2 =>
          ∑ j : Fin 2,
            ‖d7B0Inverse z θ i j‖₊)) = k := by

    calc
      _ = (Finset.univ : Finset (Fin 2)).sup
            (fun _ => k) := by

        rw [show
          (fun i : Fin 2 =>
            ∑ j : Fin 2,
              ‖d7B0Inverse z θ i j‖₊) =
            (fun _ => k) from funext hrow]

      _ = k :=
        Finset.sup_const (by simp) k

  rw [Matrix.linfty_opNorm_def, hsup]
  rfl

/-- Explicit growth constant for a chart
satisfying c*d ≤ |ζ| ≤ M. -/
def d7B0GrowthConstant (c M : ℝ) : ℝ :=
  ((1 + Real.sqrt M) / Real.sqrt 2) /
    c^(1/4 : ℝ)

/-- Growth of the inverse leading factor
in physical distance d from the endpoint.

The lower and upper chart bounds are explicit. -/
theorem d7B0Inverse_chart_bound
    (z : ℂ) (θ d c M : ℝ)
    (hd : 0 < d)
    (hc : 0 < c)
    (hl : c*d ≤ ‖z‖)
    (hu : ‖z‖ ≤ M) :

    ‖d7B0Inverse z θ‖ ≤
      d7B0GrowthConstant c M /
        d^(1/4 : ℝ) := by

  let r : ℝ := ‖z‖

  have hr : 0 < r :=
    (mul_pos hc hd).trans_le hl

  have hroot :
      Real.sqrt r ≤ Real.sqrt M :=
    Real.sqrt_le_sqrt hu

  have hsplit :
      r^(1/4 : ℝ) =
        Real.sqrt r * r^(-(1/4 : ℝ)) := by

    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add hr]

    congr 1 <;> norm_num

  have hnegative :
      r^(-(1/4 : ℝ)) ≤
        (c*d)^(-(1/4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos
      (mul_pos hc hd) hl (by norm_num)

  rw [d7B0Inverse_norm]

  change
    (r^(1/4 : ℝ) + r^(-(1/4 : ℝ))) /
      Real.sqrt 2 ≤ _

  calc
    _ = ((1 + Real.sqrt r) / Real.sqrt 2) *
          r^(-(1/4 : ℝ)) := by
      rw [hsplit]
      ring

    _ ≤ ((1 + Real.sqrt M) / Real.sqrt 2) *
          r^(-(1/4 : ℝ)) := by

      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (add_le_add le_rfl hroot)
          (Real.sqrt_nonneg 2))
        (Real.rpow_nonneg hr.le _)

    _ ≤ ((1 + Real.sqrt M) / Real.sqrt 2) *
          (c*d)^(-(1/4 : ℝ)) :=

      mul_le_mul_of_nonneg_left
        hnegative (by positivity)

    _ = _ := by

      rw [Real.mul_rpow hc.le hd.le,
        Real.rpow_neg hc.le,
        Real.rpow_neg hd.le]

      unfold d7B0GrowthConstant
      ring

/-- Complete pointwise sub-pole estimate for E.

The actual growth bound of the outer model
and the bounded weight remain hypotheses. -/
theorem d7_prefactor_chart_growth
    (N F : Mat)
    (z : ℂ) (θ d c M K W : ℝ)

    (hd : 0 < d)
    (hc : 0 < c)

    (hK : 0 ≤ K)
    (hW : 0 ≤ W)

    (hl : c*d ≤ ‖z‖)
    (hu : ‖z‖ ≤ M)

    (hN : ‖N‖ ≤ K / d^(1/4 : ℝ))
    (hF : ‖F‖ ≤ W) :

    ‖d7Prefactor N F z θ‖ ≤

      (K*W*d7B0GrowthConstant c M) /
        Real.sqrt d := by

  have hB :=
    d7B0Inverse_chart_bound
      z θ d c M hd hc hl hu

  have hquarter :
      0 < d^(1/4 : ℝ) :=
    Real.rpow_pos_of_pos hd _

  have hpow :
      d^(1/4 : ℝ) * d^(1/4 : ℝ) =
        Real.sqrt d := by

    rw [← Real.rpow_add hd,
      Real.sqrt_eq_rpow]

    congr 1 <;> norm_num

  unfold d7Prefactor

  calc
    _ ≤
        (‖N‖*‖F‖) * ‖d7B0Inverse z θ‖ :=

      (Matrix.linfty_opNorm_mul
        (N*F) (d7B0Inverse z θ)).trans

        (mul_le_mul_of_nonneg_right
          (Matrix.linfty_opNorm_mul N F)
          (norm_nonneg _))

    _ ≤
        (K/d^(1/4 : ℝ))*W *
          (d7B0GrowthConstant c M /
            d^(1/4 : ℝ)) := by

      gcongr

    _ = _ := by

      rw [← hpow]

      field_simp [hquarter.ne'] <;> ring

/-- Pointwise physical prefactor field.

The functions ζ and θ describe the chart and
the chosen trace, rather than a new branch
selection inferred from Complex.arg. -/
def d7PrefactorField
    (N F : ℂ → Mat)
    (ζ : ℂ → ℂ)
    (θ : ℂ → ℝ) :
    ℂ → Mat :=

  fun w => d7Prefactor
    (N w) (F w) (ζ w) (θ w)

/-- Uniform sub-pole growth on a punctured disk,
with explicit geometric and outer-model bounds. -/
theorem d7_prefactor_disk_growth
    (N F : ℂ → Mat)
    (ζ : ℂ → ℂ)
    (θ : ℂ → ℝ)
    (a : ℂ)
    (R c M K W : ℝ)

    (hc : 0 < c)
    (hK : 0 ≤ K)
    (hW : 0 ≤ W)

    (hl : ∀ w ∈ Metric.ball a R \ {a},
      c*‖w-a‖ ≤ ‖ζ w‖)

    (hu : ∀ w ∈ Metric.ball a R \ {a},
      ‖ζ w‖ ≤ M)

    (hN : ∀ w ∈ Metric.ball a R \ {a},
      ‖N w‖ ≤ K / ‖w-a‖^(1/4 : ℝ))

    (hF : ∀ w ∈ Metric.ball a R \ {a},
      ‖F w‖ ≤ W) :

    ∀ w ∈ Metric.ball a R \ {a},

      ‖d7PrefactorField N F ζ θ w‖ ≤

        (K*W*d7B0GrowthConstant c M) /
          Real.sqrt ‖w-a‖ := by

  intro w hw

  have hwa : w ≠ a := hw.2

  have hd : 0 < ‖w-a‖ :=
    norm_pos_iff.mpr
      (sub_ne_zero.mpr hwa)

  exact d7_prefactor_chart_growth
    (N w) (F w) (ζ w) (θ w)
    ‖w-a‖ c M K W
    hd hc hK hW
    (hl w hw) (hu w hw)
    (hN w hw) (hF w hw)

/-- Conditional application of the already
proved removable-singularity theorem.

Holomorphy of the glued physical prefactor
on the punctured disk is explicitly required.

No geometric or outer-model hypothesis
is discharged implicitly. -/
theorem d7_prefactor_removable_of_chart
    (N F : ℂ → Mat)
    (ζ : ℂ → ℂ)
    (θ : ℂ → ℝ)
    (a : ℂ)
    (R c M K W : ℝ)

    (hR : 0 < R)
    (hc : 0 < c)
    (hK : 0 ≤ K)
    (hW : 0 ≤ W)

    (hhol :
      DifferentiableOn ℂ
        (d7PrefactorField N F ζ θ)
        (Metric.ball a R \ {a}))

    (hl : ∀ w ∈ Metric.ball a R \ {a},
      c*‖w-a‖ ≤ ‖ζ w‖)

    (hu : ∀ w ∈ Metric.ball a R \ {a},
      ‖ζ w‖ ≤ M)

    (hN : ∀ w ∈ Metric.ball a R \ {a},
      ‖N w‖ ≤ K / ‖w-a‖^(1/4 : ℝ))

    (hF : ∀ w ∈ Metric.ball a R \ {a},
      ‖F w‖ ≤ W) :

    ∃ Eext : ℂ → Mat,
      DifferentiableOn ℂ Eext
        (Metric.ball a R) ∧

      (∀ w : ℂ, w ≠ a →
        Eext w = d7PrefactorField N F ζ θ w) := by

  exact d7_matrix_operator_removable

    (d7PrefactorField N F ζ θ)
    a R
    (K*W*d7B0GrowthConstant c M)

    hR hhol

    (d7_prefactor_disk_growth
      N F ζ θ a R c M K W
      hc hK hW hl hu hN hF)

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7PolarPower_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0Inverse_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0Inverse_chart_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_prefactor_chart_growth
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_prefactor_disk_growth
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_prefactor_removable_of_chart

