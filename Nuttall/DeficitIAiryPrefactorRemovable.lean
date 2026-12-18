import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open Filter Set Function
open scoped Topology Matrix.Norms.Operator

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℂ E]
  [CompleteSpace E]

/-- Multiplication by z-a removes the sub-pole
growth and gives a continuous function at a.

The original value f(a) is irrelevant. -/
theorem d7_subpole_product_continuous
    (f : ℂ → E)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)
    (hb : ∀ z ∈ Metric.ball a R \ {a},
      ‖f z‖ ≤ C / Real.sqrt ‖z-a‖) :

    ContinuousAt
      (fun z : ℂ => (z-a) • f z) a := by

  have hbound :
      ∀ᶠ z in 𝓝 a,
        ‖(z-a) • f z‖ ≤
          C * Real.sqrt ‖z-a‖ := by

    filter_upwards
      [Metric.ball_mem_nhds a hR] with z hz

    by_cases hza : z = a

    · subst z
      simp

    · have hmem :
          z ∈ Metric.ball a R \ {a} :=
        ⟨hz, hza⟩

      have hd : 0 < ‖z-a‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hza)

      have hs : 0 < Real.sqrt ‖z-a‖ :=
        Real.sqrt_pos.mpr hd

      rw [norm_smul]

      calc
        ‖z-a‖ * ‖f z‖ ≤
            ‖z-a‖ *
              (C / Real.sqrt ‖z-a‖) :=
          mul_le_mul_of_nonneg_left
            (hb z hmem) (norm_nonneg _)

        _ = (Real.sqrt ‖z-a‖)^2 *
              (C / Real.sqrt ‖z-a‖) := by
          rw [Real.sq_sqrt hd.le]

        _ = C * Real.sqrt ‖z-a‖ := by
          field_simp [hs.ne'] <;> ring

  have hc :
      Continuous (fun z : ℂ =>
        C * Real.sqrt ‖z-a‖) := by
    fun_prop

  have hlim :
      Tendsto
        (fun z : ℂ => C * Real.sqrt ‖z-a‖)
        (𝓝 a) (𝓝 0) := by

    simpa using hc.tendsto a

  have H :
      Tendsto
        (fun z : ℂ => (z-a) • f z)
        (𝓝 a) (𝓝 0) :=
    squeeze_zero_norm' hbound hlim

  simpa only [ContinuousAt, sub_self, zero_smul]
    using H

/-- The product extends holomorphically to
the entire disk, by the existing Mathlib theorem. -/
theorem d7_subpole_product_differentiable
    (f : ℂ → E)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)
    (hd :
      DifferentiableOn ℂ f
        (Metric.ball a R \ {a}))
    (hb : ∀ z ∈ Metric.ball a R \ {a},
      ‖f z‖ ≤ C / Real.sqrt ‖z-a‖) :

    DifferentiableOn ℂ
      (fun z : ℂ => (z-a) • f z)
      (Metric.ball a R) := by

  apply
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds a hR)).mp

  exact ⟨
    (differentiableOn_id.sub_const a).smul hd,
    d7_subpole_product_continuous f a R C hR hb
  ⟩

/-- Canonical removable extension.
At the center it takes the derivative of
the regularized product. -/
def d7SubpoleExtension
    (f : ℂ → E) (a : ℂ) : ℂ → E :=
  dslope (fun z : ℂ => (z-a) • f z) a

theorem d7SubpoleExtension_eq_of_ne
    (f : ℂ → E) (a z : ℂ) (hz : z ≠ a) :
    d7SubpoleExtension f a z = f z :=

  dslope_sub_smul_of_ne f hz

theorem d7SubpoleExtension_center
    (f : ℂ → E) (a : ℂ) :
    d7SubpoleExtension f a a =
      deriv (fun z : ℂ => (z-a) • f z) a :=

  dslope_same _ _

/-- Exact update formula, including the
new value at the singular point. -/
theorem d7SubpoleExtension_eq_update
    (f : ℂ → E) (a : ℂ) :
    d7SubpoleExtension f a =
      Function.update f a
        (deriv (fun z : ℂ => (z-a) • f z) a) :=

  dslope_sub_smul f a

/-- Main removable-singularity theorem.

Only holomorphy on the punctured disk and
the explicit sub-pole growth bound are assumed. -/
theorem d7_subpole_extension_differentiable
    (f : ℂ → E)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)
    (hd :
      DifferentiableOn ℂ f
        (Metric.ball a R \ {a}))
    (hb : ∀ z ∈ Metric.ball a R \ {a},
      ‖f z‖ ≤ C / Real.sqrt ‖z-a‖) :

    DifferentiableOn ℂ
      (d7SubpoleExtension f a)
      (Metric.ball a R) := by

  have hg :=
    d7_subpole_product_differentiable
      f a R C hR hd hb

  unfold d7SubpoleExtension

  exact
    (Complex.differentiableOn_dslope
      (Metric.ball_mem_nhds a hR)).mpr hg

/-- Existential interface for any complex Banach
space, including the scalar case. -/
theorem d7_subpole_removable
    (f : ℂ → E)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)
    (hd :
      DifferentiableOn ℂ f
        (Metric.ball a R \ {a}))
    (hb : ∀ z ∈ Metric.ball a R \ {a},
      ‖f z‖ ≤ C / Real.sqrt ‖z-a‖) :

    ∃ F : ℂ → E,
      DifferentiableOn ℂ F (Metric.ball a R) ∧
      (∀ z : ℂ, z ≠ a → F z = f z) := by

  refine ⟨d7SubpoleExtension f a, ?_, ?_⟩

  · exact d7_subpole_extension_differentiable
      f a R C hR hd hb

  · intro z hz
    exact d7SubpoleExtension_eq_of_ne f a z hz

/-! Entrywise matrix application. -/

/-- The extension is assembled from the four
canonical scalar extensions. -/
def d7EntrywiseExtension
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (a : ℂ) :
    ℂ → Matrix (Fin 2) (Fin 2) ℂ :=

  fun z i j =>
    d7SubpoleExtension
      (fun w : ℂ => A w i j) a z

/-- Each matrix entry has a removable singularity
under its own holomorphy and growth assumptions. -/
theorem d7_matrix_entrywise_removable
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)

    (hd : ∀ i j : Fin 2,
      DifferentiableOn ℂ
        (fun z : ℂ => A z i j)
        (Metric.ball a R \ {a}))

    (hb : ∀ (i j : Fin 2)
      (z : ℂ), z ∈ Metric.ball a R \ {a} →
        ‖A z i j‖ ≤ C / Real.sqrt ‖z-a‖) :

    (∀ i j : Fin 2,
      DifferentiableOn ℂ
        (fun z : ℂ =>
          d7EntrywiseExtension A a z i j)
        (Metric.ball a R)) ∧

    (∀ z : ℂ, z ≠ a →
      d7EntrywiseExtension A a z = A z) := by

  constructor

  · intro i j

    exact d7_subpole_extension_differentiable
      (fun z : ℂ => A z i j)
      a R C hR
      (hd i j) (hb i j)

  · intro z hz
    apply Matrix.ext
    intro i j

    exact d7SubpoleExtension_eq_of_ne
      (fun w : ℂ => A w i j) a z hz

/-- Direct matrix-valued version, in the same
operator norm as the matching theorem.

This avoids having to extract four separate
growth bounds when a matrix norm bound is known. -/
theorem d7_matrix_operator_removable
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (a : ℂ) (R C : ℝ)
    (hR : 0 < R)

    (hd :
      DifferentiableOn ℂ A
        (Metric.ball a R \ {a}))

    (hb : ∀ z ∈ Metric.ball a R \ {a},
      ‖A z‖ ≤ C / Real.sqrt ‖z-a‖) :

    ∃ Aext : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ Aext
        (Metric.ball a R) ∧
      (∀ z : ℂ, z ≠ a → Aext z = A z) :=

  d7_subpole_removable A a R C hR hd hb

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_subpole_product_continuous
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_subpole_product_differentiable
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_subpole_extension_differentiable
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_subpole_removable
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_matrix_entrywise_removable
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_matrix_operator_removable

