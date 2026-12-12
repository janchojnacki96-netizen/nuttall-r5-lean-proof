import Nuttall.DeficitIActualKAxisStripBanks
import Nuttall.DeficitICurvedRoot

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot LensCommonCollar LensHorizontalOverlap
open scoped Topology
noncomputable section

/-- Turn the checked same-chart horizontal axis-strip estimate
into signs over the full ordinary physical west and east filters.
Strict interior height is required; the end of the certified axis
band is deliberately not treated as an open regular point. -/
theorem actual_upper_K_model_Im_ordinary_banks
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {a b y : ℝ} {χ : ℝ→ℝ}
    (C : Chart q A F F₁ F₂ Z Z₁ 1)
    (hAxis : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im = Z (-(t:ℂ)))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hy : y∈Ioo (-b) b)
    (hyAxis : y∈Ioo (min (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)
      (max (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)) :
    let k := cartPoint (χ y) y
    (∀ᶠ z in 𝓝[betweenCuts a b χ] k, 0 < (F z).im) ∧
    (∀ᶠ z in 𝓝[rightPatch a b χ] k, (F z).im < 0) := by
  intro k
  have hkIm : k.im=y := cartPoint_im _ _
  have hy' : k.im∈Ioo (-b) b := by rwa [hkIm]
  have hχC : ContinuousAt χ k.im := hχ.continuousAt (Icc_mem_nhds hy'.1 hy'.2)
  let off : ℂ→ℝ := fun z => z.re-χ z.im
  have hOff : ContinuousAt off k := Complex.continuous_re.continuousAt.sub
    (hχC.comp Complex.continuous_im.continuousAt)
  have hOff₀ : off k=0 := by simp only [off,k,cartPoint_re,cartPoint_im,sub_self]
  have hOffN : ∀ᶠ z in 𝓝 k, off z∈Icc (-q.η) q.η := by
    have hFit : off k∈Ioo (-q.η) q.η := by
      rw [hOff₀]
      exact ⟨neg_lt_zero.mpr q.η_pos,q.η_pos⟩
    exact (hOff.tendsto.eventually (Ioo_mem_nhds hFit.1 hFit.2)).mono
      (fun _ hz => Ioo_subset_Icc_self hz)
  have hAxisN : ∀ᶠ z : ℂ in 𝓝 k, z.im∈axisHeights q Z := by
    have hkAxis : k.im∈Ioo (min (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im)
        (max (Z (-(q.t₀:ℂ))).im (Z (-(q.t₁:ℂ))).im) := by rwa [hkIm]
    have hEv := Complex.continuous_im.continuousAt.tendsto.eventually
      (Ioo_mem_nhds hkAxis.1 hkAxis.2)
    refine hEv.mono (fun z hz => ?_)
    rw [C.axisHeights_eq_uIcc]
    exact Ioo_subset_Icc_self hz
  have hPoint (z : ℂ) : shiftedPoint χ z.im (off z)=z := by
    apply Complex.ext
    · simp only [shiftedPoint,graphPoint,off,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      ring
    · simp only [shiftedPoint,graphPoint,off,Complex.add_im,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,zero_add,add_zero]
  constructor
  · filter_upwards [hOffN.filter_mono nhdsWithin_le_nhds,
      hAxisN.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hzOff hzAx hzB
    have Hz : off z<0 := sub_neg.mpr (show z.re<χ z.im from hzB.2.2)
    have HW := (actual_K_axis_strip_model_bank_sides C χ hAxis hzAx hzOff).1 Hz
    rw [hPoint] at HW
    rw [neg_one_mul] at HW
    linarith only [HW]
  · filter_upwards [hOffN.filter_mono nhdsWithin_le_nhds,
      hAxisN.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hzOff hzAx hzB
    have Hz : 0<off z := sub_pos.mpr (show χ z.im<z.re from hzB.2.2)
    have HE := (actual_K_axis_strip_model_bank_sides C χ hAxis hzAx hzOff).2 Hz
    rw [hPoint] at HE
    rw [neg_one_mul] at HE
    linarith only [HE]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_K_model_Im_ordinary_banks
