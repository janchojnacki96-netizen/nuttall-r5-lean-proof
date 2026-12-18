import Nuttall.DeficitIActualStoppedHSortedOldKEdgeFlux
import Nuttall.DeficitIActualStoppedHShortUpperVerticalCommonOrdinary
import Nuttall.DeficitIActualStoppedHShortLowerVerticalCommonOrdinary
import Nuttall.DeficitIActualStoppedHSortedShortOriginalVerticalFlux
import Nuttall.DeficitIActualStoppedHSortedSlabCoherentBanksAndEdges

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation

/-- A regular old short-vertical section has precisely the positive
physical travel parameter used by the corresponding upper/lower
ordinary bank theorem. It is neither the tip nor the circle endpoint. -/
theorem actual_short_original_vertical_strict_anchor
    (E : Bool→CauchyLensEndpointAssemblyData)
    {a b ρ : ℝ} (tip : Bool) {z : ℂ}
    (hTip : (E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hOut : (E tip).o=if tip then I else -I)
    (hRad : (E tip).ρ=ρ)
    (hz : z∈actualOriginalVerticalDiskPiece E tip)
    (h₀ : z≠(E tip).chart.tip)
    (h₁ : z≠(E tip).chart.tip+(E tip).o*(ρ:ℂ)) :
    ∃ t∈Ioo 0 ρ, z=cartPoint a (if tip then b+t else -b-t) := by
  obtain ⟨t,ht,he⟩ := hz
  change (E tip).chart.tip+(E tip).o*(t:ℂ)=z at he
  have htp : 0<t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h
    apply h₀
    simpa only [←h, Complex.ofReal_zero,mul_zero,add_zero] using he.symm
  have htr : t<ρ := by
    have ht' : t ≤ ρ := by simpa only [hRad] using ht.2
    refine lt_of_le_of_ne ht' ?_
    intro hh
    exact h₁ (by simpa only [hh] using he.symm)
  refine ⟨t,⟨htp,htr⟩,?_⟩
  rw [←he,hTip,hOut]
  cases tip <;> simp only [Bool.false_eq_true,if_true,if_false,cartPoint,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_neg] <;> ring

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_short_original_vertical_strict_anchor
