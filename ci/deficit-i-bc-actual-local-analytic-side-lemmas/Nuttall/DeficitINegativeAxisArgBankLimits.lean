import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Topology

/-- Passing the exact physical chart-side information to the polar
right-tail and B0 factors. The negative-axis limits use +π and −π,
not the common value of any branch chosen on the axis. -/
theorem actual_negative_axis_arg_bank_limits
    {ι : Type*} {lplus lminus : Filter ι} {z : ι→ℂ} {z₀ : ℂ}
    (hre : z₀.re < 0) (him : z₀.im=0)
    (hp : Tendsto z lplus (𝓝 z₀))
    (hm : Tendsto z lminus (𝓝 z₀))
    (hPlus : ∀ᶠ x in lplus, 0 < (z x).im)
    (hMinus : ∀ᶠ x in lminus, (z x).im < 0) :
    Tendsto (fun x => (z x).arg) lplus (𝓝 Real.pi) ∧
      Tendsto (fun x => (z x).arg) lminus (𝓝 (-Real.pi)) := by
  have hP : Tendsto z lplus (𝓝[{w : ℂ | 0 ≤ w.im}] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp,hPlus.mono (fun _ h => h.le)⟩
  have hM : Tendsto z lminus (𝓝[{w : ℂ | w.im < 0}] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm,hMinus⟩
  exact ⟨(Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hP,
    (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hM⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_negative_axis_arg_bank_limits
