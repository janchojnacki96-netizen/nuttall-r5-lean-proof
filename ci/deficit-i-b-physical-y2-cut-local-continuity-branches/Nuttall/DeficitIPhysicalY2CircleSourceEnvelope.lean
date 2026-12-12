import Nuttall.DeficitIPhysicalVerticalY2LocalEnvelope
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCut
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open scoped Topology
noncomputable section

/-- All support cases at a regular physical circle point are covered by
one envelope on targets outside the original source. In fact the
statement only needs a non-tip physical point in the strict right tube. -/
theorem physical_homogeneousY₂_off_source_local_envelope_of_local_continuity
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ)) {a b : ℝ} {χ χ'' : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    {w₀ : ℂ} (hUpperTip : w₀ ≠ cartPoint a b) (hLowerTip : w₀ ≠ cartPoint a (-b)) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*w₀.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ M : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  intro X eps d hClear hg
  let γ := physicalMomentPoint a b χ
  let Y := fun w => physicalHomogeneousY c₀ a b χ q τ d w 1
  have hReg (w : ℂ) : w = cartPoint w.re w.im := by
    apply Complex.ext <;> simp only [cartPoint_re,cartPoint_im]
  by_cases hs : w₀ ∈ range γ
  · obtain ⟨c,hc⟩ := hs
    by_cases hI : c ∈ Ioo (-b) b
    · have hc0 : cartPoint (χ c) c = w₀ := by
        change physicalMomentPoint a b χ c = w₀ at hc
        simpa only [physicalMomentPoint,if_pos hI] using hc
      have hClear' : 128 < d*χ c := by rw [← hc0,cartPoint_re] at hClear; exact hClear
      obtain ⟨M,hM⟩ := physical_homogeneousY₂_regular_cut_locally_bounded_of_local_continuity hq c₀ τ hX
        hb hI hχ hEnds hDeriv hDerivCont hSecond hClear' hg
      have hNear : ∀ᶠ w : ℂ in 𝓝 (cartPoint (χ c) c), w.im ∈ Ioo (-b) b :=
        (Complex.continuous_im.continuousAt : ContinuousAt Complex.im (cartPoint (χ c) c)).tendsto.eventually
          (Ioo_mem_nhds (by simpa only [cartPoint_im] using hI.1) (by simpa only [cartPoint_im] using hI.2))
      rw [← hc0]
      refine ⟨M,?_⟩
      filter_upwards [hNear,hM] with w hw hMw
      intro hoff
      apply hMw
      intro he
      apply hoff
      refine ⟨w.im,?_⟩
      change physicalMomentPoint a b χ w.im = w
      rw [physicalMomentPoint,if_pos hw,← he]
      exact (hReg w).symm
    · have hc0 : cartPoint a c = w₀ := by
        change physicalMomentPoint a b χ c = w₀ at hc
        simpa only [physicalMomentPoint,if_neg hI] using hc
      have hClear' : 128 < d*a := by rw [← hc0,cartPoint_re] at hClear; exact hClear
      have hneUpper : c ≠ b := fun e => hUpperTip (by rw [← hc0,e])
      have hneLower : c ≠ -b := fun e => hLowerTip (by rw [← hc0,e])
      have hOut : b < c ∨ c < -b := by
        rcases lt_or_gt_of_ne hneUpper with hL | hR
        · right
          rcases lt_or_gt_of_ne hneLower with h | h
          · exact h
          · exact (hI ⟨h,hL⟩).elim
        · exact Or.inl hR
      rcases hOut with hUp|hLo
      · obtain ⟨M,hM⟩ := physical_upper_vertical_Y₂_local_envelope hq c₀ τ hX hb hχ hEnds
          hUp hClear' hg
        have hNear : ∀ᶠ w : ℂ in 𝓝 (cartPoint a c), b < w.im :=
          (Complex.continuous_im.continuousAt : ContinuousAt Complex.im (cartPoint a c)).tendsto.eventually
            (Ioi_mem_nhds (by simpa only [cartPoint_im] using hUp))
        rw [← hc0]
        refine ⟨M,?_⟩
        filter_upwards [hNear,hM] with w hw hMw
        intro hoff
        apply hMw
        intro he
        apply hoff
        refine ⟨w.im,?_⟩
        change physicalMomentPoint a b χ w.im = w
        have hn : w.im ∉ Ioo (-b) b := fun H => (not_lt_of_ge hw.le) H.2
        rw [physicalMomentPoint,if_neg hn,← he]
        exact (hReg w).symm
      · obtain ⟨M,hM⟩ := physical_lower_vertical_Y₂_local_envelope hq c₀ τ hX hb hχ hEnds
          hEven hDeriv hLo hClear' hg
        have hNear : ∀ᶠ w : ℂ in 𝓝 (cartPoint a c), w.im < -b :=
          (Complex.continuous_im.continuousAt : ContinuousAt Complex.im (cartPoint a c)).tendsto.eventually
            (Iio_mem_nhds (by simpa only [cartPoint_im] using hLo))
        rw [← hc0]
        refine ⟨M,?_⟩
        filter_upwards [hNear,hM] with w hw hMw
        intro hoff
        apply hMw
        intro he
        apply hoff
        refine ⟨w.im,?_⟩
        change physicalMomentPoint a b χ w.im = w
        have hn : w.im ∉ Ioo (-b) b := fun H => (not_lt_of_ge hw.le) H.1
        rw [physicalMomentPoint,if_neg hn,← he]
        exact (hReg w).symm
  · have hD := physicalY2_hasDerivAt_off_actual_source c₀ hb hχ hEnds hs hg
    have hn : ContinuousAt (fun w => ‖Y w‖) w₀ := hD.continuousAt.norm
    refine ⟨‖Y w₀‖+1,?_⟩
    filter_upwards [hn.eventually (Iio_mem_nhds (show ‖Y w₀‖ < ‖Y w₀‖+1 by linarith))] with w hw
    intro _
    exact hw.le

/-- Compatibility: no measurability outside the physical cut is used. -/
theorem physical_homogeneousY₂_off_source_local_envelope
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ)) {a b : ℝ} {χ χ'' : ℝ → ℝ}
    (hb : 0 < b) (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    {w₀ : ℂ} (hUpperTip : w₀ ≠ cartPoint a b) (hLowerTip : w₀ ≠ cartPoint a (-b)) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*w₀.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    ∃ M : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  exact physical_homogeneousY₂_off_source_local_envelope_of_local_continuity (a:=a) (b:=b) (χ:=χ) (χ'':=χ'') (w₀:=w₀)
    hq c₀ τ hX hb hχ hEnds hEven hDeriv hDerivCont hSecond hUpperTip hLowerTip

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_off_source_local_envelope

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_off_source_local_envelope_of_local_continuity
