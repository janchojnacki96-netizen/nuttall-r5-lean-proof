module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

public section

namespace Nuttall.DeficitI

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Dominated convergence to zero in the L² seminorm along a
countably generated filter. The majorant is a genuine L² function. -/
theorem tendsto_eLpNorm_two_zero_of_dominated
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → α → E} {b : α → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ)
    (hb : MemLp b 2 μ)
    (hdom : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (0 : E))) :
    Tendsto (fun i => eLpNorm (u i) 2 μ) l (𝓝 0) := by
  have hfin : (∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) hb.eLpNorm_lt_top
    simpa using h.ne
  have hc : Continuous (fun z : E => ‖z‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp continuous_enorm
  have hm : ∀ᶠ i in l, AEMeasurable (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) μ :=
    Eventually.of_forall (fun i => (hc.comp_aestronglyMeasurable (hu i)).aemeasurable)
  have hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x‖ₑ ^ (2 : ℝ) ≤ ‖b x‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hdom] with i hi
    filter_upwards [hi] with x hx
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have hz : ∀ᵐ x ∂μ, Tendsto (fun i => ‖u i x‖ₑ ^ (2 : ℝ)) l (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa only [Function.comp_def, enorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      (hc.tendsto (0 : E)).comp hx
  have hI : Tendsto (fun i => ∫⁻ x, ‖u i x‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_filter_of_dominated_convergence'
        (f := fun _ : α => 0) (fun x => ‖b x‖ₑ ^ (2 : ℝ)) hm hd hfin hz)
  have hs : Tendsto (fun i => (∫⁻ x, ‖u i x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (2 : ℝ))] using
      ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hI
  refine Filter.Tendsto.congr (fun i => ?_) hs
  symm
  simpa using eLpNorm_eq_lintegral_rpow_enorm_toReal
    (p := (2 : ℝ≥0∞)) (by norm_num) (by simp) (hu i)

/-- The same result for L² classes, with no assumption of uniform
convergence of their chosen representatives. -/
theorem tendsto_Lp_two_of_dominated
    {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → α → E} {v b : α → E}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : MemLp v 2 μ)
    (hb : MemLp b 2 μ)
    (hdom : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x - v x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (v x))) :
    Tendsto (fun i => (hu i).toLp (u i)) l (𝓝 (hv.toLp v)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).2
  apply tendsto_eLpNorm_two_zero_of_dominated
    (b := b) (fun i => ((hu i).sub hv).aestronglyMeasurable) hb hdom
  filter_upwards [hlim] with x hx
  simpa only [Pi.sub_apply, sub_self] using
    hx.sub (tendsto_const_nhds : Tendsto (fun _ : ι => v x) l (𝓝 (v x)))

end Nuttall.DeficitI
