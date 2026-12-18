import Nuttall.DeficitICauchyActualStoppedH
import Mathlib.Order.Filter.Finite

/-! The literal stopped-row selector admits the unshifted exterior
branch on a whole open right half-plane, not just on the real axis.
A separate elementary continuity transfer restores equality at a
far-right point on a finite exceptional horizontal level. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

/-- The true right rail is bounded on the same middle height band
once its literal graph is included in the actual compact lip. -/
theorem d8ActualStopped_rightRail_bounded_of_native_lip
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (ρ : ℝ) (χ : ℝ→ℝ) (Lip : Set ℂ)
    (hCompact : IsCompact Lip)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y) y∈Lip) :
    ∃ Xr : ℝ, ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xr := by
  obtain ⟨Xr,hB⟩ := isBounded_iff_forall_norm_le.mp hCompact.isBounded
  refine ⟨Xr,?_⟩
  intro y hy
  let z := cartPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y) y
  have hz : z∈Lip := hRail y hy
  have hR : z.re≤Xr :=
    (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans (hB z hz))
  simpa only [z,cartPoint_re] using hR

/-- Pointwise physical right branch on every admitted far-right complex
point, including those with an exceptional event height. -/
theorem d8ActualStoppedH_eq_raw_none_right_halfPlane
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool→ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (Xcut : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xcut)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xcut)
    {z : ℂ} (hz : Xcut<z.re) :
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z =
      d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell none z := by
  have hDist (tip : Bool) : max Q.R (E tip).ρ ≤ ‖z-(E tip).chart.tip‖ := by
    have hR := (le_abs_self (z-(E tip).chart.tip).re).trans
      (Complex.abs_re_le_norm (z-(E tip).chart.tip))
    rw [Complex.sub_re] at hR
    linarith only [hR,hCenter tip,hz]
  have hN (tip : Bool) : ¬ d8ActualStoppedEndpointChartRegion E Q F tip z :=
    fun H => (not_lt_of_ge ((le_max_left _ _).trans (hDist tip))) H.1
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell
    (fun tip => (le_max_right _ _).trans (hDist tip))]
  have hLabel : d8ActualStoppedOuterLensLabel E Q ρ F χ z=none := by
    by_cases hL : z.im<d8ActualStoppedLensSeam E Q false
    · simp only [d8ActualStoppedOuterLensLabel,if_pos hL,if_neg (hN false)]
    by_cases hU : d8ActualStoppedLensSeam E Q true<z.im
    · simp only [d8ActualStoppedOuterLensLabel,if_neg hL,if_pos hU,if_neg (hN true)]
    have hy : z.im∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true) :=
      ⟨le_of_not_gt hL,le_of_not_gt hU⟩
    have hRight := (hRail z.im hy).trans_lt hz
    have hOut : z.re < d8ActualStoppedLensMiddleAbscissa E Q ρ χ false z.im ∨
        d8ActualStoppedLensMiddleAbscissa E Q ρ χ true z.im < z.re := Or.inr hRight
    simp only [d8ActualStoppedOuterLensLabel,if_neg hL,if_neg hU,openedGraphLipRegion,if_pos hOut]
  rw [hLabel]

theorem d8ActualStoppedH_eventually_eq_raw_none_right_halfPlane
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool→ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (Xcut : ℝ)
    (hCenter : ∀ tip : Bool, (E tip).chart.tip.re+max Q.R (E tip).ρ≤Xcut)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true y≤Xcut)
    {z : ℂ} (hz : Xcut<z.re) :
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 z]
      d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell none :=
  ((Complex.continuous_re.tendsto z).eventually (Ioi_mem_nhds hz)).mono
    (fun _ hw => d8ActualStoppedH_eq_raw_none_right_halfPlane
      E Q F n p a b u h R lam d ε ρ χ c ell Xcut hCenter hRail hw)

/-- Restore an equality at a point on an event horizontal using a
cofinal vertical approach inside an actual open neighborhood. Both
continuity inputs are genuinely needed; no boundary value assigned
at an artificial seam is inferred merely from measure-zero. -/
theorem continuousAt_eq_of_eq_off_finite_horizontal_events
    (Y : Finset ℝ) {U : Set ℂ} {z : ℂ} (hU : U∈𝓝 z)
    {f g : ℂ→ℂ} (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hEq : ∀ w∈U, w.im∉Y → f w=g w) : f z=g z := by
  let P (y : ℝ) := z+((y-z.im:ℝ):ℂ)*I
  have hP : Continuous P :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
  have hAt : P z.im=z := by simp [P]
  have hPt : Tendsto P (𝓝[>] z.im) (𝓝 z) := by
    have hP₀ : ContinuousAt P z.im := hP.continuousAt
    simpa only [hAt] using hP₀.tendsto.mono_left nhdsWithin_le_nhds
  have hIm (y : ℝ) : (P y).im=y := by
    simp [P,Complex.add_im,Complex.mul_im] <;> ring
  have hY : ∀ᶠ y : ℝ in 𝓝[>] z.im, y∉Y := by
    have hAll : ∀ᶠ y : ℝ in 𝓝[>] z.im, ∀ v∈Y, y≠v := by
      apply (Y.eventually_all).2
      intro v hv
      by_cases hh : v=z.im
      · rw [hh]
        have hPos : ∀ᶠ y : ℝ in 𝓝[>] z.im, z.im<y := self_mem_nhdsWithin
        exact hPos.mono (fun _ hy => hy.ne')
      · exact eventually_ne_nhdsWithin (fun H : z.im=v => hh H.symm)
    exact hAll.mono (fun _ h hy => h _ hy rfl)
  have hFg : (fun y => f (P y)) =ᶠ[𝓝[>] z.im] (fun y => g (P y)) := by
    filter_upwards [hPt.eventually hU,hY] with y hy hY'
    exact hEq (P y) hy (by rwa [hIm])
  exact tendsto_nhds_unique ((hf.tendsto.comp hPt).congr' hFg) (hg.tendsto.comp hPt)

end Nuttall.DeficitI
