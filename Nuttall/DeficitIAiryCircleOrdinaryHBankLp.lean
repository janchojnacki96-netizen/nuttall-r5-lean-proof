import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-! Square integrability of the two existing ordinary row-bank
values under literal circle arclength. Finite deletion supplies
only measurability; the input uniform amplitude does the work. -/
namespace Nuttall.DeficitI

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix ENNReal

noncomputable section

set_option autoImplicit false

private theorem norm_row_le_sum (r : Fin 2→ℂ) : ‖r‖≤∑ j, ‖r j‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).2 ?_
  intro j
  exact Finset.single_le_sum (fun i _ => norm_nonneg (r i)) (Finset.mem_univ j)

/-- Given the checked ordinary row-bank values, both are L² on
the exact angular arclength measure. This is not a theorem about
nontangential convergence. The norm cap is uniform right up to
the excluded angles; finiteness alone would not suffice. -/
theorem circle_ordinary_H_bank_memLp_of_sum_norm
    {ρ C : ℝ}
    {γ : ℝ→ℂ} {S : ℂ→Fin 2→ℂ}
    {Pinv Ninv : ℂ→Matrix (Fin 2) (Fin 2) ℂ}
    (hγ : Continuous γ)
    (bad : Set ℝ) (hBad : bad.Finite) :
    let turn := Ico (0:ℝ) (2*Real.pi)
    let good := turn \ bad
    let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict turn
    let inner := fun θ : ℝ => S (γ θ) ᵥ* Pinv (γ θ)
    let outer := fun θ : ℝ => S (γ θ) ᵥ* Ninv (γ θ)
    (∀ θ∈good, ContinuousAt S (γ θ) ∧ ContinuousAt Pinv (γ θ) ∧ ContinuousAt Ninv (γ θ)) →
    (∀ θ∈good, (∑ j, ‖inner θ j‖)≤C ∧ (∑ j, ‖outer θ j‖)≤C) →
    MemLp inner 2 μ ∧ MemLp outer 2 μ := by
  classical
  intro turn good μ inner outer hLocal hBound
  let μ₀ : Measure ℝ := volume.restrict turn
  have hTurn : MeasurableSet turn := measurableSet_Ico
  have hGood : MeasurableSet good := hTurn.diff hBad.measurableSet
  have hAE : ∀ᵐ θ ∂μ₀, θ∈good := by
    filter_upwards [ae_restrict_mem (μ:=volume) hTurn,hBad.countable.ae_notMem μ₀]
      with θ ht hb
    exact ⟨ht,hb⟩
  letI : IsFiniteMeasure μ₀ := ⟨by
    change (volume.restrict turn) univ < ∞
    rw [Measure.restrict_apply_univ]
    change volume (Ico (0:ℝ) (2*Real.pi))<∞
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top⟩
  have hLp (row : ℝ→Fin 2→ℂ) (hc : ContinuousOn row good)
      (hb : ∀ θ∈good, ‖row θ‖≤C) : MemLp row 2 μ := by
    have hm : Measurable (good.piecewise row (fun _ => (0:Fin 2→ℂ))) :=
      hc.measurable_piecewise continuousOn_const hGood
    have heq : good.piecewise row (fun _ => (0:Fin 2→ℂ)) =ᵐ[μ₀] row := by
      filter_upwards [hAE] with θ hθ
      simp [Set.piecewise,hθ]
    have hs : AEStronglyMeasurable row μ₀ := hm.aestronglyMeasurable.congr heq
    have H : MemLp row 2 μ₀ := MemLp.of_bound hs C (hAE.mono hb)
    exact H.smul_measure ENNReal.ofReal_ne_top
  have hRow (N : ℂ→Matrix (Fin 2) (Fin 2) ℂ)
      (hn : ∀ θ∈good, ContinuousAt N (γ θ)) :
      ContinuousOn (fun θ : ℝ => S (γ θ) ᵥ* N (γ θ)) good := by
    intro θ hθ
    have hS : ContinuousAt S (γ θ) := (hLocal θ hθ).1
    let op := fun x : (Fin 2→ℂ)×Matrix (Fin 2) (Fin 2) ℂ => x.1 ᵥ* x.2
    have hOp : Continuous op := continuous_fst.matrix_vecMul continuous_snd
    have hPair : Tendsto (fun w : ℂ => (S w,N w)) (𝓝 (γ θ)) (𝓝 (S (γ θ),N (γ θ))) :=
      hS.tendsto.prodMk_nhds (hn θ hθ).tendsto
    have hP : ContinuousAt (fun w : ℂ => S w ᵥ* N w) (γ θ) :=
      (hOp.tendsto _).comp hPair
    have hH : ContinuousAt (fun t : ℝ => S (γ t) ᵥ* N (γ t)) θ :=
      hP.tendsto.comp hγ.continuousAt.tendsto
    exact hH.continuousWithinAt
  refine ⟨hLp inner (hRow Pinv (fun θ hθ => (hLocal θ hθ).2.1)) ?_,
      hLp outer (hRow Ninv (fun θ hθ => (hLocal θ hθ).2.2)) ?_⟩
  · intro θ hθ
    exact (norm_row_le_sum _).trans (hBound θ hθ).1
  · intro θ hθ
    exact (norm_row_le_sum _).trans (hBound θ hθ).2

end

#print axioms Nuttall.DeficitI.circle_ordinary_H_bank_memLp_of_sum_norm

end Nuttall.DeficitI
