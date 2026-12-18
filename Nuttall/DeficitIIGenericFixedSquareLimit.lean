import Nuttall.DeficitIActualStoppedHSortedSquareExhaustion
import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

open scoped Topology BigOperators Interval Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1500000 in
/-- Weight-independent exhaustion of the actual
    stopped native contour by physical squares.

    The row H is arbitrary, but the native sources,
    orientation, Hminus and Delta are unchanged.

    Global representation is a conclusion,
    not an assumption. -/
theorem native_row_hRep_of_fixed_square_formulas
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent →
      CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (H : ℂ → D8Row)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent →
      D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) :

    let h := fun w => (H w).ofLp k

    let W := fun w => h w/(w-z)

    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))

    let A := d10StoppedSource E M R

    let y := fun j s => ((A j).point s).im

    let G := fun j s =>
      (cauchyArcCauchyScale
        (d10StoppedOrientation circle kind j : ℂ) *
        ((A j).tangent s/((A j).point s-z))) *
        (d8RowMul (Hminus j s) (Δ j s)).ofLp k

    (∀ j, IntegrableOn (G j) (A j).support volume) →

    Tendsto outer atTop (𝓝 0) →

    (∀ᶠ T : ℝ in atTop,
      h z = cauchyArcCauchyScale 1 * outer T +
        ∑ j, ∫ s in
          (A j).support ∩ {s : ℝ | |y j s|≤T},
          G j s) →

    h z = ∑ j, ∫ s in (A j).support, G j s := by

  intro h W outer A y G hInt hOuter hFixed

  -- Dominated convergence on each original
  -- native source, with its own restricted measure.

  have hNative (j : D8StoppedArcIndex E M R) :
      Tendsto
        (fun T : ℝ => ∫ s in
          (A j).support ∩ {s : ℝ | |y j s|≤T},
          G j s)
        atTop
        (𝓝 (∫ s in (A j).support, G j s)) := by

    let μ := volume.restrict (A j).support

    let B := fun T : ℝ =>
      {s : ℝ | |y j s|≤T}

    have hB (T : ℝ) : MeasurableSet (B T) :=
      measurableSet_le
        (Complex.continuous_im.measurable.comp
          (A j).point_measurable).abs
        measurable_const

    have hD :
        Tendsto
          (fun T : ℝ =>
            ∫ s, (B T).indicator (G j) s ∂μ)
          atTop
          (𝓝 (∫ s, G j s ∂μ)) := by

      apply
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun s => ‖G j s‖)

      · -- Measurability of every truncated density.

        exact Eventually.of_forall
          (fun T =>
            (hInt j).aestronglyMeasurable.indicator
              (hB T))

      · -- The original absolute density dominates
        -- every height truncation.

        exact Eventually.of_forall
          (fun T => Eventually.of_forall
            (fun s => by
              by_cases hs : s ∈ B T
              · rw [indicator_of_mem hs]
              · rw [indicator_of_notMem hs,norm_zero]
                exact norm_nonneg _))

      · -- Integrable majorant on the SAME support.

        exact (hInt j).norm

      · -- Every fixed native point is eventually
        -- included in the growing physical window.

        exact Eventually.of_forall
          (fun s =>
            (tendsto_const_nhds :
              Tendsto (fun _ : ℝ => G j s)
                atTop (𝓝 (G j s))).congr'
              ((eventually_ge_atTop (|y j s|)).mono
                (fun T hT =>
                  (indicator_of_mem
                    (show s ∈ B T from hT) _).symm)))

    -- Recover the exact geometric truncation.
    -- No change of variable or orientation.

    have hEq (T : ℝ) :
        (∫ s, (B T).indicator (G j) s ∂μ) =
          ∫ s in (A j).support ∩ B T, G j s := by

      rw [integral_indicator (hB T)]

      change
        (∫ s, G j s
          ∂((volume.restrict (A j).support).restrict
            (B T))) = _

      rw [Measure.restrict_restrict (hB T),
        inter_comm]

    simpa only [hEq] using hD

  -- Finite sum over the actual dependent
  -- native arc index.

  have hL :=
    (hOuter.const_mul (cauchyArcCauchyScale 1)).add
      (tendsto_finsetSum
        (Finset.univ : Finset (D8StoppedArcIndex E M R))
        (fun j _ => hNative j))

  rw [mul_zero,zero_add] at hL

  -- The finite-square identity identifies the
  -- limit with the ORIGINAL row at the target.

  exact tendsto_nhds_unique
    tendsto_const_nhds
    (hL.congr' (hFixed.mono (fun _ he => he.symm)))

end
end Nuttall.DeficitII
