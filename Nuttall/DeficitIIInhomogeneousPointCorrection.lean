import Nuttall.DeficitICauchyNativeRowSmallNorm
import Nuttall.DeficitICauchyNativeRowOperatorNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open scoped BigOperators InnerProductSpace Matrix.Norms.Operator
open scoped ComplexConjugate Topology ENNReal

noncomputable section

/-- Inhomogeneous counterpart of D8 small norm.

h is the correction trace, not the full
constant-normalized trace on infinite rays.
g₀ is the padded forcing jump. -/
theorem c56_inhomogeneous_jump_bound
    {ι : Type*} [Fintype ι]

    (Cminus :
      D8TraceRows ι (Fin 2) →L[ℂ]
        D8TraceRows ι (Fin 2))

    (g g₀ h : D8TraceRows ι (Fin 2))
    (Δ : ι → ℝ → D8JumpMatrix)
    (η : ℝ)

    (hη : 0 ≤ η)

    (hfixed : h = Cminus g)

    (hJump : ∀ i, ∀ᵐ t ∂volume,
      (g-g₀).ofLp i t =
        d8RowMul (h.ofLp i t) (Δ i t))

    (hCap : ∀ i, ∀ᵐ t ∂volume,
      ‖Δ i t‖ ≤ η)

    (hSmall :
      ‖Cminus‖*(Real.sqrt 2*η) ≤ 1/2) :

    ‖g‖ ≤ 2*‖g₀‖ ∧

    ‖h‖ ≤ 2*‖Cminus‖*‖g₀‖ := by

  let δ := Real.sqrt 2*η

  have hδ : 0 ≤ δ := by
    unfold δ
    positivity

  have hDiff :
      ‖g-g₀‖ ≤ δ*‖h‖ := by

    apply d8TraceRows_norm_le_mul_of_ae hδ

    intro i

    filter_upwards [hJump i,hCap i]
      with t ht hcap

    rw [ht]

    exact d8_row_mul_norm_le_of_bound
      (h.ofLp i t) (Δ i t) η hcap

  have hh :
      ‖h‖ ≤ ‖Cminus‖*‖g‖ := by

    rw [hfixed]

    exact Cminus.le_opNorm g

  have hDiff' :
      ‖g-g₀‖ ≤ (1/2)*‖g‖ := by

    calc
      _ ≤ δ*‖h‖ := hDiff

      _ ≤ δ*(‖Cminus‖*‖g‖) :=
        mul_le_mul_of_nonneg_left hh hδ

      _ = (‖Cminus‖*δ)*‖g‖ := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hSmall (norm_nonneg g)

  have hTri :
      ‖g‖ ≤ ‖g₀‖+‖g-g₀‖ := by

    calc
      ‖g‖ = ‖g₀+(g-g₀)‖ := by
        rw [show g₀+(g-g₀)=g by abel]

      _ ≤ _ := norm_add_le _ _

  have hg : ‖g‖ ≤ 2*‖g₀‖ := by
    linarith only [hTri,hDiff']

  refine ⟨hg,?_⟩

  exact hh.trans
    ((mul_le_mul_of_nonneg_left
      hg (norm_nonneg Cminus)).trans_eq
        (by ring))

/-- The actual, oriented, padded Cauchy test
at a fixed off-contour point.

Conjugation is used ONLY to express the
existing integral as an L² inner product. -/
def c56TestFunction
    (A : CauchyAnalyticSource)
    (σ w : ℂ) : ℝ → ℂ :=
  A.support.indicator
    (fun t =>
      conj
        (cauchyArcCauchyScale σ *
          (A.tangent t/(A.point t-w))))

theorem c56_test_memLp
    (A : CauchyAnalyticSource)
    (σ w : ℂ)
    (hw : w ∉ A.closedSource) :

    MemLp (c56TestFunction A σ w)
      2 (volume : Measure ℝ) := by

  obtain ⟨r,hr,hgap⟩ :=
    A.gap_of_notMem_closedSource hw

  let μ := volume.restrict A.support

  let k (t : ℝ) :=
    conj
      (cauchyArcCauchyScale σ *
        (A.tangent t/(A.point t-w)))

  have hInv :
      MemLp
        (fun t => (A.point t-w)⁻¹)
        2 μ :=
    A.inverse_memLp w r hr hgap

  have hMeas :
      AEStronglyMeasurable k μ := by

    unfold k

    exact
      (Complex.continuous_conj.measurable.comp
        (measurable_const.mul
          (A.tangent_measurable.div
            (A.point_measurable.sub
              measurable_const)))
      ).aestronglyMeasurable

  have hLocal : MemLp k 2 μ := by

    refine
      (hInv.norm.const_mul
        (‖cauchyArcCauchyScale σ‖ *
          max 0 A.speedBound)).mono'
            hMeas ?_

    filter_upwards [
      ae_restrict_mem A.support_measurable]
      with t ht

    have hSpeed :
        ‖A.tangent t‖ ≤ max 0 A.speedBound :=
      (A.tangent_bound t ht).trans
        (le_max_right _ _)

    unfold k

    rw [Complex.norm_conj,
      div_eq_mul_inv,norm_mul,norm_mul]

    calc
      _ =
        (‖cauchyArcCauchyScale σ‖ *
          ‖A.tangent t‖) *
          ‖(A.point t-w)⁻¹‖ := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            hSpeed (norm_nonneg _))
          (norm_nonneg _)

  unfold c56TestFunction

  exact
    (memLp_indicator_iff_restrict
      A.support_measurable.nullMeasurableSet
      ).mpr hLocal

def c56PointTest
    (A : CauchyAnalyticSource)
    (σ w : ℂ)
    (hw : w ∉ A.closedSource) :
    CauchyArcL2 :=
  (c56_test_memLp A σ w hw).toLp
    (c56TestFunction A σ w)

/-- Exact evaluation of the existing
CauchyAnalyticSource.apply. -/
theorem c56_apply_eq_inner
    (A : CauchyAnalyticSource)
    (σ w : ℂ)
    (hw : w ∉ A.closedSource)
    (f : CauchyArcL2) :

    A.apply σ f w =
      inner ℂ (c56PointTest A σ w hw) f := by

  rw [MeasureTheory.L2.inner_def]

  unfold CauchyAnalyticSource.apply

  rw [← integral_indicator
    A.support_measurable]

  apply integral_congr_ae

  have hTest :
      (c56PointTest A σ w hw : ℝ → ℂ)
        =ᵐ[volume] c56TestFunction A σ w :=
    MemLp.coeFn_toLp
      (c56_test_memLp A σ w hw)

  filter_upwards [hTest] with t ht

  rw [RCLike.inner_apply',ht]

  by_cases hs : t ∈ A.support <;>
    simp [c56TestFunction,hs]

/-- All tests on the SAME finite physical
source family, retaining each orientation. -/
def c56ContourTest
    {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ)
    (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource) :
    CauchyFiniteArcContourL2 ι :=
  WithLp.toLp 2
    (fun i => c56PointTest
      (A i) (σ i) w (hw i))

/-- Pointwise correction of the represented
inhomogeneous row.

The same g supplies the boundary equation
and the actual physical Cauchy representation.
No new contour, trace or row is selected. -/
theorem c56_actual_point_correction
    {ι : Type*} [Fintype ι]

    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ)

    (H : ℂ → D8Row)
    (Hinf : D8Row)

    (g g₀ : D8TraceRows ι (Fin 2))

    (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource)

    -- Output of the inhomogeneous bound.
    (hg : ‖g‖ ≤ 2*‖g₀‖)

    -- EXACT representation of this row
    -- with its original normalization.
    (hRep : ∀ k : Fin 2,

      (H w).ofLp k-Hinf.ofLp k =

        ∑ i, (A i).apply (σ i)
          ((d8TraceRowCoordinate g k).ofLp i)
          w) :

    ∀ k : Fin 2,

      ‖(H w).ofLp k-Hinf.ofLp k‖ ≤

        2*‖c56ContourTest A σ w hw‖*
          ‖g₀‖ := by

  intro k

  let T := c56ContourTest A σ w hw
  let f := d8TraceRowCoordinate g k

  have hCoord : ‖f‖ ≤ ‖g‖ := by

    apply (sq_le_sq₀
      (norm_nonneg f)
      (norm_nonneg g)).mp

    rw [d8TraceRows_norm_sq_coordinate g]

    exact Finset.single_le_sum
      (fun j _ =>
        sq_nonneg ‖d8TraceRowCoordinate g j‖)
      (Finset.mem_univ k)

  have hExact :
      (H w).ofLp k-Hinf.ofLp k =
        inner ℂ T f := by

    rw [hRep k,PiLp.inner_apply]

    apply Finset.sum_congr rfl

    intro i hi

    exact c56_apply_eq_inner
      (A i) (σ i) w (hw i)
      (f.ofLp i)

  rw [hExact]

  calc
    _ ≤ ‖T‖*‖f‖ :=
      norm_inner_le_norm T f

    _ ≤ ‖T‖*‖g‖ :=
      mul_le_mul_of_nonneg_left
        hCoord (norm_nonneg T)

    _ ≤ ‖T‖*(2*‖g₀‖) :=
      mul_le_mul_of_nonneg_left
        hg (norm_nonneg T)

    _ = _ := by unfold T; ring

end
end Nuttall.DeficitII
