import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIActualKAxisStripBanks

namespace Nuttall.DeficitI
open Complex Set Filter CurvedRoot CurvedQuarterRoot TruncatedDeformation LensCommonCollar
open Airy Airy.Saddle
open scoped Topology
noncomputable section

/-- At a literal regular upper K axis point the two model-sector
approaches have opposite argument limits, not one principal value.
The model-imaginary bank signs come from the checked horizontal
axis-strip chart; they are recorded explicitly on the same filters. -/
theorem actual_upper_K_negative_axis_argument_and_table_banks
    {a b y : ℝ} {χ : ℝ→ℝ} {F : ℂ→ℂ}
    (hF : ContinuousAt F (cartPoint (χ y) y))
    (hRe : (F (cartPoint (χ y) y)).re < 0) (hIm : (F (cartPoint (χ y) y)).im=0)
    (hW : ∀ᶠ z in 𝓝[betweenCuts a b χ] (cartPoint (χ y) y), 0 < (F z).im)
    (hE : ∀ᶠ z in 𝓝[rightPatch a b χ] (cartPoint (χ y) y), (F z).im < 0) :
    let k := cartPoint (χ y) y
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    Tendsto (fun z => (F z).arg) ℓW (𝓝 Real.pi) ∧
    Tendsto (fun z => (F z).arg) ℓE (𝓝 (-Real.pi)) ∧
    (∀ᶠ z in ℓW, d7CircleTableSector (F z).arg=Ray.negative.plusSide) ∧
    (∀ᶠ z in ℓE, d7CircleTableSector (F z).arg=Ray.negative.minusSide) := by
  intro k ℓW ℓE
  have hFW : Tendsto F ℓW (𝓝[{v : ℂ | 0 ≤ v.im}] (F k)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hF.tendsto.mono_left nhdsWithin_le_nhds,
      hW.mono (fun _ hz => hz.le)⟩
  have hFE : Tendsto F ℓE (𝓝[{v : ℂ | v.im < 0}] (F k)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hF.tendsto.mono_left nhdsWithin_le_nhds,hE⟩
  have hAW : Tendsto (fun z => (F z).arg) ℓW (𝓝 Real.pi) :=
    (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hRe hIm).comp hFW
  have hAE : Tendsto (fun z => (F z).arg) ℓE (𝓝 (-Real.pi)) :=
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hRe hIm).comp hFE
  refine ⟨hAW,hAE,?_,?_⟩
  · filter_upwards [hAW.eventually (Ioi_mem_nhds (show 2*Real.pi/3 < Real.pi by linarith [Real.pi_pos]))]
      with z hz
    have hp : 2*Real.pi/3 < (F z).arg := hz
    have h₁ : ¬ (F z).arg < -(2*Real.pi/3) := by linarith [Real.pi_pos]
    have h₂ : ¬ (F z).arg < 0 := by linarith [Real.pi_pos]
    simp only [d7CircleTableSector, if_neg h₁, if_neg h₂, if_neg (not_lt_of_gt hp)] <;> rfl
  · filter_upwards [hAE.eventually (Iio_mem_nhds (show -Real.pi < -(2*Real.pi/3) by linarith [Real.pi_pos]))]
      with z hz
    have hp : (F z).arg < -(2*Real.pi/3) := hz
    simp only [d7CircleTableSector, if_pos hp] <;> rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_K_negative_axis_argument_and_table_banks
