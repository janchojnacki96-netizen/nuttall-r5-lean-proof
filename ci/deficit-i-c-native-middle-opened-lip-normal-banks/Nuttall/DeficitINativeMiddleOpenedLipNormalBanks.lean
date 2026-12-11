import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitIOpenedGraphLipBankLabels

/-! Fit the upward side test to the actual native graph
arclength. The existing height-budget receipt, not a newly
chosen parametrization or an assumed tangent angle, certifies
the sign of the physical vertical tangent. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensHorizontalOverlap
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Exact signed tangent data on an interior native middle
graph point. The finite secant height budget survives taking
the derivative, and the ratio is that of the same abscissa. -/
theorem CauchyPhysicalGraphHeightBudget.upward_tangent_ratio
    {W : ℝ→ℂ} {g : ℝ→ℝ} {L a b V s xp : ℝ} {v : ℂ}
    (D : CauchyPhysicalGraphHeightBudget W g L a b V) (hs : s∈Ioo 0 L)
    (hW : HasDerivAt W v s) (hg : HasDerivAt g xp (W s).im) :
    1/V≤v.im ∧ v.re=xp*v.im := by
  have hIm : HasDerivAt (fun t : ℝ => (W t).im) v.im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hW
  have hRe : HasDerivAt (fun t : ℝ => (W t).re) v.re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hW
  have hHi : ∀ᶠ t in 𝓝[>] (0:ℝ), t<L-s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hs.2))
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have hSlope : ∀ᶠ t in 𝓝[>] (0:ℝ), 1/V≤t⁻¹ • ((W (s+t)).im-(W s).im) := by
    filter_upwards [hHi,hPos] with t ht hp
    have hst : s+t∈Icc 0 L := ⟨by linarith only [hs.1,hp],by linarith only [ht]⟩
    have H := D.between s ⟨hs.1.le,hs.2.le⟩ (s+t) hst (by linarith only [hp])
    have hquo : 1/V≤((W (s+t)).im-(W s).im)/t :=
      (div_le_div_iff₀ D.speed_pos hp).2 (by nlinarith only [H])
    simpa only [smul_eq_mul,inv_mul_eq_div] using hquo
  have hV : 1/V≤v.im := ge_of_tendsto hIm.tendsto_slope_zero_right hSlope
  have hEq : (fun t : ℝ => (W t).re) =ᶠ[𝓝 s] fun t => g (W t).im := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    have H := congrArg Complex.re (D.onGraph t ht)
    simpa [graphPoint,Complex.mul_re] using H
  have hComp : HasDerivAt (fun t : ℝ => g (W t).im) (xp*v.im) s := hg.comp s hIm
  exact ⟨hV,hRe.unique (hComp.congr_of_eventuallyEq hEq)⟩

/-- Reuse the exact geometry of a native middle lip graph to
label both directed normal banks of the same physical point
and tangent. No global assumption about height monotonicity
of the endpoint turning pieces is used. -/
theorem CauchyPhysicalGraphHeightBudget.openedLipNormal_limit
    {A : Type*} [TopologicalSpace A] (H : Option Bool→ℂ→A)
    {W : ℝ→ℂ} {left right χ : ℝ→ℝ} {L a b V s xp : ℝ} {v : ℂ}
    (leftLip : Bool) (ε τ : ℝ) (hε : ε=1 ∨ ε= -1) (hτ : τ=1 ∨ τ= -1)
    (D : CauchyPhysicalGraphHeightBudget W (if leftLip then left else right) L a b V)
    (hs : s∈Ioo 0 L) (hW : HasDerivAt W v s)
    (hX : HasDerivAt (if leftLip then left else right) xp (W s).im)
    (hL : ContinuousAt left (W s).im) (hR : ContinuousAt right (W s).im)
    (hχ : ContinuousAt χ (W s).im)
    (hOrder : left (W s).im<χ (W s).im ∧ χ (W s).im<right (W s).im)
    (hcP : ContinuousAt (H (if leftLip then none else some false)) (W s))
    (hcM : ContinuousAt (H (if leftLip then some true else none)) (W s)) :
    let r := if ε*τ=1 then (if leftLip then none else some false) else
      (if leftLip then some true else none)
    Tendsto (fun t : ℝ => H
      (openedGraphLipRegion left right χ (W s+((((ε*τ)*t:ℝ):ℂ)*Complex.I)*v))
      (W s+((((ε*τ)*t:ℝ):ℂ)*Complex.I)*v)) (𝓝[>] (0:ℝ)) (𝓝 (H r (W s))) := by
  intro r
  have hAt : (W s).re=(if leftLip then left else right) (W s).im := by
    have H' := congrArg Complex.re (D.onGraph s ⟨hs.1.le,hs.2.le⟩)
    simpa [graphPoint,Complex.mul_re] using H'
  obtain ⟨hRate,hTan⟩ := D.upward_tangent_ratio hs hW hX
  have hUp : 0<v.im := (div_pos zero_lt_one D.speed_pos).trans_le hRate
  have hσ : ε*τ=1 ∨ ε*τ= -1 := by
    rcases hε with he|he <;> rcases hτ with ht|ht <;> rw [he,ht] <;> norm_num
  exact openedGraphLip_normal_limit_of_fixed_label_germs H leftLip (ε*τ) hσ
    hAt hX hTan hUp hL hR hχ hOrder hcP hcM

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyPhysicalGraphHeightBudget.upward_tangent_ratio
#print axioms Nuttall.DeficitI.CauchyPhysicalGraphHeightBudget.openedLipNormal_limit
