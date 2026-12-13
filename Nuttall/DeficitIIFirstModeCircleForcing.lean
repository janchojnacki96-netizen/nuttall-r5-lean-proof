import Nuttall.DeficitIIFirstModeAiryCircleTrace
import Nuttall.DeficitICauchyNativeJumpDensityMeasurable
import Nuttall.DeficitICauchyNativeRowSmallNorm
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped BigOperators InnerProductSpace
open scoped Matrix Matrix.Norms.Operator
open scoped ComplexConjugate ENNReal

noncomputable section

/-- Exact circumference of the original
24-cell endpoint frame. -/
theorem c58_circle_length_sum
    (E : CauchyLensEndpointAssemblyData) :

    (∑ j : Fin 24, E.cellLen j) =
      2*Real.pi*E.ρ := by

  unfold CauchyLensEndpointAssemblyData.cellLen
    cauchyLensCircleCellLen

  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range]

  change E.ρ *
    cauchyLensCircleCut E.α E.β 24 = _

  rw [(cauchyLensCircleCut_nodes
    E.α E.β).2.2.2]

  ring

/-- The actual native index of a circle cell.
Frame cells have exactly one native source. -/
def c58CircleIndex
    (stop : D10ActualStoppedContour)
    (j : Bool × Fin 24) :
    D8StoppedArcIndex stop.E stop.N stop.R :=
  ⟨.inl (j.1,.inl j.2), ⟨0, by change 0 < 1; decide⟩⟩

/-- Exact energy identity for the same
Euclidean L² row space used by D8. -/
private theorem c58_lp_energy
    (f : Lp D8Row 2 (volume : Measure ℝ)) :

    ‖f‖^2 = ∫ s : ℝ, ‖f s‖^2 := by

  calc
    ‖f‖^2 = (inner ℂ f f).re :=
      InnerProductSpace.norm_sq_eq_re_inner
        (𝕜 := ℂ) f

    _ = _ := by
      rw [MeasureTheory.L2.inner_def]

      have H :=
        Complex.reCLM.integral_comp_comm
          (MeasureTheory.L2.integrable_inner
            (𝕜 := ℂ) f f)

      calc
        _ = ∫ s : ℝ, (inner ℂ (f s) (f s)).re := by
          simpa only [Function.comp_def, Complex.reCLM_apply] using H.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with s
          exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f s)).symm

/-- Forcing on BOTH actual Airy circles.

The supplied native Delta is retained.
B17 identifies and bounds its oriented
circle values at the original points.

No forcing on other contour pieces
is assumed. -/
theorem c58_native_circle_forcing
    (stop : D10ActualStoppedContour)
    (q : ℕ)
    (a b u h R lam d ε η B G L : ℝ)
    (χ : ℝ → ℝ)

    (circle : Bool → ℝ)

    (Δ :
      D8StoppedArcIndex stop.E stop.N stop.R →
        ℝ → D8JumpMatrix)

    (Hinf : D8Row)

    (hq : 0 < q)
    (he : 0 < ε)

    (hRadius :
      ∀ tip : Bool, (stop.E tip).ρ = ε^8)

    (budget : D7CircleBudget
      (q:ℝ) (ε^8)
      (firstModeAiryDecay stop.Q) ε
      stop.Q.V⁻¹
      (firstModeCircleModelCap η B G L)
      (Real.exp (G/2)) (Real.exp G)) :

    let A (j : Bool × Fin 24) :=
      d10StoppedSource
        stop.E stop.N stop.R
        (c58CircleIndex stop j)

    let Ac :=
      firstModeCircleJumpConstant
        stop.Q η B G L

    -- Exact native jump identification.
    (∀ j : Bool × Fin 24,
      ∀ᵐ s ∂volume.restrict (A j).support,

        Δ (c58CircleIndex stop j) s =

          firstModeStoppedCircleJump
            stop q a b u h R lam d ε χ
            j.1 (decide (circle j.1 = 1))
            ((A j).point s)-1) →

    -- Actual paired B17 receipts,
    -- at almost every original source point.
    (∀ j : Bool × Fin 24,
      ∀ᵐ s ∂volume.restrict (A j).support,

        let v := (A j).point s
        let w := if j.1 then v else conj v

        ∃ T : D7CircleTrace
          (q:ℝ) (ε^8)
          (firstModeAiryDecay stop.Q) ε
          stop.Q.V⁻¹
          (firstModeCircleModelCap η B G L)
          (Real.exp (G/2)) (Real.exp G),

          d7CircleMatching T false =
            firstModeStoppedCircleMatching
              stop q a b u h R lam d ε χ
              true w ∧

          d7CircleMatching T true =
            firstModeStoppedCircleMatching
              stop q a b u h R lam d ε χ
              false (conj w)) →

    (∀ j : Bool × Fin 24,
      AEStronglyMeasurable
        (Δ (c58CircleIndex stop j))
        (volume.restrict (A j).support)) →

    ∃ g₀ : D8TraceRows
        (Bool × Fin 24) (Fin 2),

      (∀ j : Bool × Fin 24,
        (g₀.ofLp j : ℝ → D8Row) =ᵐ[volume]
          (A j).support.indicator
            (fun s =>
              d8RowMul Hinf
                (Δ (c58CircleIndex stop j) s))) ∧

      ‖g₀‖ ≤
        Real.sqrt (8*Real.pi) *
          ‖Hinf‖*Ac/((q:ℝ)*ε^12) := by

  intro A Ac hLiteral hTrace hMeas

  let J := Ac/((q:ℝ)*(ε^8)^2)

  let ℓ (j : Bool × Fin 24) :=
    (stop.E j.1).cellLen j.2

  let f (j : Bool × Fin 24) (s : ℝ) :=
    d8RowMul Hinf
      (Δ (c58CircleIndex stop j) s)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hAc : 0 ≤ Ac := by
    have hc := budget.hc
    have hK := budget.hK
    have hW := budget.hW
    have hM := budget.hM

    unfold Ac firstModeCircleJumpConstant
      d7CircleConstant d7AuxConstant

    positivity

  have hJ : 0 ≤ J := by
    unfold J
    positivity

  -- Original arclength support, without
  -- a new angular parametrization.
  have hSupport (j : Bool × Fin 24) :
      (A j).support = Icc 0 (ℓ j) := by

    change
      ((stop.E j.1).analyticSource
        (.inl j.2)).support = _

    rw [(stop.E j.1).analyticSource_support]

    rfl

  have hLen (j : Bool × Fin 24) :
      0 ≤ ℓ j :=
    ((stop.E j.1).cellFinite
      j.2).length_nonneg

  have hFinite (j : Bool × Fin 24) :
      IsFiniteMeasure
        (volume.restrict (A j).support) := by

    constructor

    rw [Measure.restrict_apply_univ,
      hSupport j,Real.volume_Icc]

    exact ENNReal.ofReal_lt_top

  -- B17: the SAME oriented native jump.
  have hCap (j : Bool × Fin 24) :
      ∀ᵐ s ∂volume.restrict (A j).support,
        ‖Δ (c58CircleIndex stop j) s‖ ≤ J := by

    filter_upwards [hLiteral j,hTrace j]
      with s hLit hT

    let v := (A j).point s
    let w := if j.1 then v else conj v

    obtain ⟨T,hU,hD⟩ := hT

    have H :=
      firstMode_stopped_circle_bounds
        stop q a b u h R lam d ε η B G L
        χ w budget T hU hD
        (decide (circle j.1 = 1))

    rw [hLit]

    cases ht : j.1

    · simpa [w,v,ht,J,Ac] using H.2

    · simpa [w,v,ht,J,Ac] using H.1

  -- Constant normalization is integrated
  -- ONLY on these finite circle cells.
  have hH (j : Bool × Fin 24) :
      MemLp (fun _ : ℝ => Hinf)
        2 (volume.restrict (A j).support) := by

    letI := hFinite j

    exact memLp_const _

  have hfMeas (j : Bool × Fin 24) :
      AEStronglyMeasurable (f j)
        (volume.restrict (A j).support) :=

    d8RowMul_aestronglyMeasurable
      aestronglyMeasurable_const (hMeas j)

  -- Existing D8 literal density producer.
  have hf (j : Bool × Fin 24) :
      MemLp (f j) 2
        (volume.restrict (A j).support) :=

    d8JumpDensity_memLp
      (fun _ => Hinf)
      (Δ (c58CircleIndex stop j))
      (hH j) (hCap j) (hfMeas j)

  have hPad (j : Bool × Fin 24) :
      MemLp ((A j).support.indicator (f j))
        2 (volume : Measure ℝ) :=

    (memLp_indicator_iff_restrict
      (A j).support_measurable.nullMeasurableSet
      ).mpr (hf j)

  let g₀ : D8TraceRows
      (Bool × Fin 24) (Fin 2) :=

    WithLp.toLp 2
      (fun j => (hPad j).toLp
        ((A j).support.indicator (f j)))

  have hg (j : Bool × Fin 24) :
      (g₀.ofLp j : ℝ → D8Row) =ᵐ[volume]
        (A j).support.indicator (f j) :=
    (hPad j).coeFn_toLp

  let T := Real.sqrt 2*J*‖Hinf‖

  -- Integrate the square on each actual
  -- finite arclength cell.
  have hCell (j : Bool × Fin 24) :
      ‖g₀.ofLp j‖^2 ≤ T^2*ℓ j := by

    let μ := volume.restrict (A j).support

    letI := hFinite j

    have hBound :
        ∀ᵐ s ∂μ, ‖f j s‖^2 ≤ T^2 := by

      filter_upwards [hCap j] with s hs

      exact pow_le_pow_left₀
        (norm_nonneg _)
        (d8_row_mul_norm_le_of_bound
          Hinf
          (Δ (c58CircleIndex stop j) s)
          J hs) 2

    have hInt :=
      integral_mono_ae

        ((memLp_two_iff_integrable_sq_norm
          (hfMeas j)).mp (hf j))

        (show Integrable
          (fun _ : ℝ => T^2) μ from
          integrable_const _)

        hBound

    have hVol :
        (volume : Measure ℝ).real
          (A j).support = ℓ j := by

      rw [hSupport j,
        Real.volume_real_Icc_of_le (hLen j),
        sub_zero]

    change
      (∫ s in (A j).support, ‖f j s‖^2) ≤
        ∫ s in (A j).support, T^2 at hInt

    rw [setIntegral_const,smul_eq_mul,
      hVol] at hInt

    calc
      ‖g₀.ofLp j‖^2 =
          ∫ s : ℝ, ‖g₀.ofLp j s‖^2 :=
        c58_lp_energy _

      _ = ∫ s : ℝ,
          ‖(A j).support.indicator (f j) s‖^2 :=

        integral_congr_ae
          ((hg j).mono
            (fun s hs => congrArg (fun w : D8Row => ‖w‖^2) hs))

      _ = ∫ s in (A j).support, ‖f j s‖^2 := by

        rw [← integral_indicator
          (A j).support_measurable]

        apply integral_congr_ae

        exact Eventually.of_forall
          (fun s => by
            by_cases hs : s ∈ (A j).support <;>
              simp [hs])

      _ ≤ T^2*ℓ j := by

        simpa only [mul_comm] using hInt

  -- EXACT sum of both physical circumferences.
  have hTotalLen :
      (∑ j : Bool × Fin 24, ℓ j) =
        4*Real.pi*ε^8 := by

    rw [Fintype.sum_prod_type]
    have hbFin : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hbFin, Finset.sum_insert (by decide), Finset.sum_singleton]

    simp only [ℓ,c58_circle_length_sum,hRadius]

    ring

  have hEnergy :
      ‖g₀‖^2 ≤ T^2*(4*Real.pi*ε^8) := by

    rw [cauchyContourL2_norm_sq]

    calc
      _ ≤ ∑ j : Bool × Fin 24, T^2*ℓ j :=
        Finset.sum_le_sum
          (fun j _ => hCell j)

      _ = _ := by
        rw [← Finset.mul_sum,hTotalLen]

  have hScale :
      T^2*(4*Real.pi*ε^8) =

        (Real.sqrt (8*Real.pi)*
          ‖Hinf‖*Ac/((q:ℝ)*ε^12))^2 := by

    unfold T J

    simp only [
      mul_pow,div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt
        (by positivity : 0 ≤ 8*Real.pi)]

    field_simp [hqR.ne',he.ne'] <;> ring

  refine ⟨g₀,hg,?_⟩

  exact
    (sq_le_sq₀
      (norm_nonneg _)
      (by positivity)).mp
      (hEnergy.trans_eq hScale)

end
end Nuttall.DeficitII
