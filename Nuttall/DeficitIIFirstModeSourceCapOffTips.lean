import Nuttall.DeficitIIFirstModeRegularCurvedSourceCap
import Nuttall.DeficitIIFirstModeShortVerticalBanks
import Nuttall.DeficitIIFirstModeCauchyAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open TruncatedDeformation HomogeneousRow
open scoped Topology
noncomputable section

/-- Literal ambient first-mode Cauchy entry at a non-tip point. The
curved and straight source cases use ordinary banks with the same
source orientation, and the complement uses the exact analytic row. -/
theorem firstModeY₂_local_cap_off_tips
    {q p : ℕ} {a b d ε : ℝ} {w₀ : ℂ} {χ χ₂ : ℝ → ℝ}
    (c : Fin p → ℂ) (hb : 0 < b) (hd : 0 < d)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hDX : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ t ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ t) t)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hSlit : w₀ ∈ slitPlane) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖firstModeY₂ q p a b d ε χ c w‖ ≤ B := by
  let Y := firstModeY₂ q p a b d ε χ c
  by_cases hs : w₀ ∈ range (physicalMomentPoint a b χ)
  · obtain ⟨y,hy⟩ := hs
    by_cases hMid : y ∈ Ioo (-b) b
    · have he : cartPoint (χ y) y = w₀ := by
        simpa only [physicalMomentPoint,if_pos hMid] using hy
      rw [← he] at hSlit ⊢
      exact firstModeY₂_local_cap_at_strict_curved_source c hd hMid (hRight y hMid)
        hχ hEnds hDX hDC hD₂ hI hSlit
    · have he : cartPoint a y = w₀ := by
        simpa only [physicalMomentPoint,if_neg hMid] using hy
      have hneA : y ≠ b := fun e => hA (by rw [← he,e])
      have hneB : y ≠ -b := fun e => hB (by rw [← he,e])
      have hOut : b < y ∨ y < -b := by
        by_contra! h
        exact hMid ⟨lt_of_le_of_ne h.2 hneB.symm,lt_of_le_of_ne h.1 hneA⟩
      have hBanks : ∃ L R : ℂ,
          Tendsto Y (𝓝[{z : ℂ | z.re<a}] w₀) (𝓝 L) ∧
          Tendsto Y (𝓝[{z : ℂ | a<z.re}] w₀) (𝓝 R) := by
        rcases hOut with hu | hl
        · obtain ⟨L,R,hL,hR,_⟩ := firstMode_vertical_Y₂_ordinary_banks
            (t:=y-b) c true hb hd (sub_pos.mpr hu) hχ hEnds hI
          have hEq : b+(y-b)=y := by ring
          refine ⟨L,R,?_,?_⟩
          · rw [← he]
            simpa only [if_true,hEq] using hL
          · rw [← he]
            simpa only [if_true,hEq] using hR
        · obtain ⟨L,R,hL,hR,_⟩ := firstMode_vertical_Y₂_ordinary_banks
            (t:= -b-y) c false hb hd (sub_pos.mpr hl) hχ hEnds hI
          have hEq : -b-(-b-y)=y := by ring
          refine ⟨L,R,?_,?_⟩
          · rw [← he]
            simpa only [Bool.false_eq_true,if_false,hEq] using hL
          · rw [← he]
            simpa only [Bool.false_eq_true,if_false,hEq] using hR
      obtain ⟨L,R,hL,hR⟩ := hBanks
      have hWL : ∀ᶠ w in 𝓝[{z : ℂ | z.re<a}] w₀, ‖Y w‖ < ‖L‖+1 :=
        (continuous_norm.continuousAt.tendsto.comp hL).eventually (Iio_mem_nhds (by linarith))
      have hER : ∀ᶠ w in 𝓝[{z : ℂ | a<z.re}] w₀, ‖Y w‖ < ‖R‖+1 :=
        (continuous_norm.continuousAt.tendsto.comp hR).eventually (Iio_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff] at hWL hER
      have hHeight : Tendsto Complex.im (𝓝 w₀) (𝓝 y) := by
        rw [← he]
        simpa only [cartPoint_im] using
          ((Complex.continuous_im.continuousAt : ContinuousAt Complex.im (cartPoint a y)).tendsto)
      have hNear : ∀ᶠ w in 𝓝 w₀, w.im ∉ Ioo (-b) b := by
        rcases hOut with hu | hl
        · filter_upwards [hHeight.eventually (Ioi_mem_nhds hu)] with w hw
          exact fun H => (not_lt_of_ge (le_of_lt (show b < w.im from hw))) H.2
        · filter_upwards [hHeight.eventually (Iio_mem_nhds hl)] with w hw
          exact fun H => (not_lt_of_ge (le_of_lt (show w.im < -b from hw))) H.1
      refine ⟨max (‖L‖+1) (‖R‖+1),?_⟩
      filter_upwards [hNear,hWL,hER] with w hwn hwL hwR
      intro hoff
      rcases lt_trichotomy w.re a with hlt | heq | hgt
      · exact (hwL hlt).le.trans (le_max_left _ _)
      · exfalso
        apply hoff
        refine ⟨w.im,?_⟩
        rw [physicalMomentPoint,if_neg hwn]
        exact Complex.ext (by rw [cartPoint_re,heq]) (by rw [cartPoint_im])
      · exact (hwR hgt).le.trans (le_max_right _ _)
  · have hAn := firstModeY₂_analyticOnNhd_signed c hb hχ hEnds hI w₀ hs
    refine ⟨‖Y w₀‖+1,?_⟩
    filter_upwards [hAn.continuousAt.norm.eventually
      (Iio_mem_nhds (show ‖Y w₀‖ < ‖Y w₀‖+1 by linarith))] with w hw
    exact fun _ => hw.le

end
end Nuttall.DeficitII
