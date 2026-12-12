import Nuttall.DeficitICurvedQuarterRoot

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot
open scoped Topology ComplexConjugate
noncomputable section

/-- Ordinary K west/east filters reflect to the same physical banks
at the opposite height. This preserves west/east in physical plane,
even though the signed model argument changes. -/
theorem actual_K_conj_tendsto_same_ordinary_banks
    {a b y : ℝ} {χ : ℝ→ℝ} (hy : y∈Ioo (-b) b)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t) :
    let k := cartPoint (χ y) y
    let km := cartPoint (χ (-y)) (-y)
    Tendsto (conj : ℂ→ℂ) (𝓝[betweenCuts a b χ] k) (𝓝[betweenCuts a b χ] km) ∧
    Tendsto (conj : ℂ→ℂ) (𝓝[rightPatch a b χ] k) (𝓝[rightPatch a b χ] km) := by
  intro k km
  have hP : conj k=km := by
    apply Complex.ext
    · simp only [Complex.conj_re,k,km,cartPoint_re,hEven y hy]
    · simp only [Complex.conj_im,k,km,cartPoint_im]
  have hC : Tendsto (conj : ℂ→ℂ) (𝓝 k) (𝓝 km) := by
    rw [←hP]
    exact Complex.continuous_conj.continuousAt
  have hneg (t : ℝ) (ht : t∈Ioo (-b) b) : -t∈Ioo (-b) b := by
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hC.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (conj z).im∈Ioo (-b) b ∧ a<(conj z).re ∧ (conj z).re<χ (conj z).im
    simpa only [Complex.conj_im,Complex.conj_re,hEven z.im hz.1] using
      (show -z.im∈Ioo (-b) b ∧ a<z.re ∧ z.re<χ z.im from ⟨hneg z.im hz.1,hz.2⟩)
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hC.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (conj z).im∈Ioo (-b) b ∧ a<(conj z).re ∧ χ (conj z).im<(conj z).re
    simpa only [Complex.conj_im,Complex.conj_re,hEven z.im hz.1] using
      (show -z.im∈Ioo (-b) b ∧ a<z.re ∧ χ z.im<z.re from ⟨hneg z.im hz.1,hz.2⟩)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_conj_tendsto_same_ordinary_banks
