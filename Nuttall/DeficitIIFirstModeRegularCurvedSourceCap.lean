import Nuttall.DeficitIIFirstModeOldKLiteralBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open TruncatedDeformation HomogeneousRow
open scoped Topology
noncomputable section

/-- At a strict regular point of the original curved source, the signed
first-mode Cauchy entry is locally bounded on the entire off-source
neighborhood, not just on either fixed angular sector. -/
theorem firstModeY₂_local_cap_at_strict_curved_source
    {q p : ℕ} {a b d ε y : ℝ} {χ χ₂ : ℝ → ℝ}
    (c : Fin p → ℂ) (hd : 0 < d)
    (hy : y ∈ Ioo (-b) b) (ha : a < χ y)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDX : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ t ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ t) t)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hkSlit : cartPoint (χ y) y ∈ slitPlane) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 (cartPoint (χ y) y),
      w ∉ range (physicalMomentPoint a b χ) →
      ‖firstModeY₂ q p a b d ε χ c w‖ ≤ B := by
  let k := cartPoint (χ y) y
  let Y := firstModeY₂ q p a b d ε χ c
  let W := {w : ℂ | w.re < χ w.im}
  let E := {w : ℂ | χ w.im < w.re}
  obtain ⟨L,hL,hR⟩ := firstModeY₂_regular_K_ordinary_banks c hd hy hχ hEnds hDX hDC hD₂ hI hkSlit
  let R := L-(kernelPolynomial c).eval k * firstModeWeight q d ε k
  have hSides := actual_K_sorted_strict_side_filters
    (X:=χ) (Swest:=W) (Seast:=E) hy ha (EventuallyEq.rfl)
    (fun _ hw => hw) (fun _ hw => hw)
  have hW : Tendsto Y (𝓝[W] k) (𝓝 L) := hL.mono_left hSides.1
  have hE : Tendsto Y (𝓝[E] k) (𝓝 R) := hR.mono_left hSides.2
  have hWL : ∀ᶠ w in 𝓝[W] k, ‖Y w‖ < ‖L‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hW).eventually
      (Iio_mem_nhds (by linarith))
  have hEL : ∀ᶠ w in 𝓝[E] k, ‖Y w‖ < ‖R‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hE).eventually
      (Iio_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff] at hWL hEL
  have hNear : ∀ᶠ w in 𝓝 k, w.im ∈ Ioo (-b) b := by
    have H : Tendsto Complex.im (𝓝 k) (𝓝 y) := by
      simpa only [k,cartPoint_im] using
        ((Complex.continuous_im.continuousAt : ContinuousAt Complex.im k).tendsto)
    exact H.eventually (Ioo_mem_nhds hy.1 hy.2)
  refine ⟨max (‖L‖+1) (‖R‖+1),?_⟩
  filter_upwards [hNear,hWL,hEL] with w hwn hwL hwR
  intro hoff
  rcases lt_trichotomy w.re (χ w.im) with hlt | heq | hgt
  · exact (hwL hlt).le.trans (le_max_left _ _)
  · exfalso
    apply hoff
    refine ⟨w.im,?_⟩
    rw [physicalMomentPoint,if_pos hwn]
    exact Complex.ext (by rw [cartPoint_re,heq]) (by rw [cartPoint_im])
  · exact (hwR hgt).le.trans (le_max_right _ _)

end
end Nuttall.DeficitII
