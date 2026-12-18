import Nuttall.DeficitIIFirstModeCircleTestBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

open scoped BigOperators InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-- Exact normalization of one existing C56 test.

    The proof follows the verified C63 L² energy
    identity. No tangent or denominator bound
    is introduced. -/
theorem c67_point_test_norm_sq_eq_energy
    (A : CauchyAnalyticSource)
    (σ w : ℂ)
    (hw : w ∉ A.closedSource)
    (hσ : ‖σ‖ = 1) :

    ‖c56PointTest A σ w hw‖^2 =

      (4*Real.pi^2)⁻¹ *
        (∫ s in A.support,
          ‖A.tangent s‖^2 /
            ‖A.point s-w‖^2) := by

  let f := c56PointTest A σ w hw

  have hScale :
      ‖cauchyArcCauchyScale σ‖ =
        (2*Real.pi)⁻¹ := by

    rw [cauchyArcCauchyScale,
      norm_div,hσ,norm_mul,
      Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity :
        0 < 2*Real.pi),one_div]

  have hCoeff :
      ‖cauchyArcCauchyScale σ‖^2 =
        (4*Real.pi^2)⁻¹ := by

    rw [hScale]

    field_simp [Real.pi_ne_zero] <;> ring

  -- Verified C63 energy pattern.
  have hEnergy :
      ‖f‖^2 = ∫ s : ℝ, ‖f s‖^2 := by

    calc
      _ = (inner ℂ f f).re :=
        InnerProductSpace.norm_sq_eq_re_inner
          (𝕜 := ℂ) f

      _ = _ := by

        rw [MeasureTheory.L2.inner_def]

        have H :=
          Complex.reCLM.integral_comp_comm
            (MeasureTheory.L2.integrable_inner
              (𝕜 := ℂ) f f)

        calc
          _ = ∫ s : ℝ,
              (inner ℂ (f s) (f s)).re := by
            simpa only [Function.comp_def,
              Complex.reCLM_apply] using H.symm

          _ = _ := by

            apply integral_congr_ae

            filter_upwards with s

            exact
              (InnerProductSpace.norm_sq_eq_re_inner
                (𝕜 := ℂ) (f s)).symm

  have hAE :
      (f : ℝ → ℂ) =ᵐ[volume]
        c56TestFunction A σ w :=

    (c56_test_memLp A σ w hw).coeFn_toLp

  change ‖f‖^2 = _

  calc
    _ = ∫ s : ℝ, ‖f s‖^2 := hEnergy

    _ = ∫ s in A.support,
          (4*Real.pi^2)⁻¹ *
            (‖A.tangent s‖^2 /
              ‖A.point s-w‖^2) := by

      rw [← integral_indicator
        A.support_measurable]

      apply integral_congr_ae

      filter_upwards [hAE] with s hs

      rw [hs]

      by_cases ht : s ∈ A.support

      · simp only [c56TestFunction,
          Set.indicator_of_mem ht,
          Complex.norm_conj,
          norm_mul,norm_div,
          mul_pow,div_pow,hCoeff]

      · simp [c56TestFunction,ht]

    _ = _ := by rw [integral_const_mul]

/-- Exact Hilbert-sum normalization.

    Reusable for every literal native family.
    There is no factor Fintype.card. -/
theorem c67_contour_test_norm_sq_eq_energy
    {ι : Type*} [Fintype ι]
    (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ)
    (w : ℂ)
    (hw : ∀ i, w ∉ (A i).closedSource)
    (hσ : ∀ i, ‖σ i‖ = 1) :

    ‖c56ContourTest A σ w hw‖^2 =

      (4*Real.pi^2)⁻¹ *
        (∑ i, ∫ s in (A i).support,
          ‖(A i).tangent s‖^2 /
            ‖(A i).point s-w‖^2) := by

  classical

  rw [cauchyContourL2_norm_sq]

  calc
    _ = ∑ i,
          (4*Real.pi^2)⁻¹ *
            (∫ s in (A i).support,
              ‖(A i).tangent s‖^2 /
                ‖(A i).point s-w‖^2) := by

      apply Finset.sum_congr rfl

      intro i hi

      exact c67_point_test_norm_sq_eq_energy
        (A i) (σ i) w (hw i) (hσ i)

    _ = _ := by rw [← Finset.mul_sum]

/-- C67: the actual upper parallel native family.

    Consumes precisely the local C65 exclusion
    and the exact C66 energy.

    The native orientation is -1, not a
    newly chosen sign. -/
theorem c67_native_upper_parallel_test_budget
    (stop : D10ActualStoppedContour)
    {e lam B dlo : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (right : Bool)
    (circle : Bool → ℝ)
    (he : 0 < e)
    (hB : 0 < B) :

    let R := stop.R right (.inl (true,true))

    let w := c18W S.a S.b z

    let V := d8LensTurnSpeedCap dlo

    let A (i : Fin R.cells.count) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,.inl (true,true)),i⟩

    let σ (i : Fin R.cells.count) : ℂ :=
      (d10StoppedOrientation
        (E := stop.E)
        (N := stop.N)
        (R := stop.R)
        circle
        (fun _ => d8StoppedLipParent_direction)
        ⟨.inr (right,.inl (true,true)),i⟩ : ℝ)

    ∀ hw : ∀ i, w ∉ (A i).closedSource,

      -- Exact outputs of C66.
      ((∑ i, ∫ s in (A i).support,
          ‖(A i).tangent s‖^2 /
            ‖(A i).point s-w‖^2)
        =
        ∫ s in Icc 0 R.parentLength,
          1/‖R.parentPoint s-w‖^2) ∧

      (∑ i, ∫ s in (A i).support,
          ‖(A i).tangent s‖^2 /
            ‖(A i).point s-w‖^2)
        ≤ 4*V/(stop.Q.my*B^2*e^2) →

      let T := c56ContourTest A σ w hw

      ‖T‖^2 =
        (4*Real.pi^2)⁻¹ *
          (∫ s in Icc 0 R.parentLength,
            1/‖R.parentPoint s-w‖^2) ∧

      ‖T‖^2 ≤
        V/(Real.pi^2*stop.Q.my*B^2*e^2) := by

  intro R w V A σ hw hC66 T

  -- Literal orientation of the upper radial arm.
  have hσ (i : Fin R.cells.count) :
      ‖σ i‖ = 1 := by

    have H : σ i = ((-1:ℝ):ℂ) := rfl

    rw [H,Complex.norm_real,Real.norm_eq_abs]

    norm_num

  have hExact :
      ‖T‖^2 =
        (4*Real.pi^2)⁻¹ *
          (∑ i, ∫ s in (A i).support,
            ‖(A i).tangent s‖^2 /
              ‖(A i).point s-w‖^2) :=

    c67_contour_test_norm_sq_eq_energy
      A σ w hw hσ

  refine ⟨?_,?_⟩

  · rw [hExact,hC66.1]

  · calc
      _ ≤ (4*Real.pi^2)⁻¹ *
            (4*V/(stop.Q.my*B^2*e^2)) := by

        rw [hExact]

        exact mul_le_mul_of_nonneg_left
          hC66.2 (by positivity)

      _ = _ := by

        field_simp [Real.pi_ne_zero,
          stop.Q.my_pos.ne',hB.ne',he.ne']
          <;> ring

end
end Nuttall.DeficitII
