import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! An arbitrary finite horizontal event schedule is harmless for the
native signed normal probes, even for a horizontal arc at an event
height. The only exceptional bases would have nonzero vertical tangent
at an exact prescribed height, a discrete and hence null level fibre.
The discarded horizontal part is clipped on the right so the literal
terminal real tail is never lost, even when zero is an event height. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

theorem regularHeightFibre_countable (f v : ℝ→ℝ) (y : ℝ) :
    {s | f s=y ∧ v s≠0 ∧ HasDerivAt f (v s) s}.Countable := by
  let S := {s | f s=y ∧ v s≠0 ∧ HasDerivAt f (v s) s}
  have hDisc : IsDiscrete S := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro s hs
    change f s=y ∧ v s≠0 ∧ HasDerivAt f (v s) s at hs
    let L := 𝓝[≠] s ⊓ 𝓟 S
    have hN : ∀ᶠ t in L, slope f s t≠0 :=
      (hs.2.2.tendsto_slope.eventually_ne hs.2.1).filter_mono inf_le_left
    have hS : ∀ᶠ t in L, t∈S := (eventually_mem_principal S).filter_mono inf_le_right
    apply eventually_false_iff_eq_bot.mp
    filter_upwards [hN,hS] with t ht htS
    change f t=y ∧ v t≠0 ∧ HasDerivAt f (v t) t at htS
    exact ht (by rw [slope_def_field,htS.1,hs.1,sub_self,zero_div])
  letI : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hDisc
  change Countable S
  exact (TopologicalSpace.separableSpace_iff_countable (α := S)).mp
    (inferInstance : TopologicalSpace.SeparableSpace S)

/-- At an exact event height, almost every differentiable base has
zero vertical tangent component. No global graph monotonicity. -/
theorem ae_regular_derivative_zero_at_event_height
    (f v : ℝ→ℝ) (U : Set ℝ) (Y : Finset ℝ)
    (hD : ∀ᵐ s ∂volume.restrict U, HasDerivAt f (v s) s) :
    ∀ᵐ s ∂volume.restrict U, ∀ y∈Y, f s=y → v s=0 := by
  apply (Y.eventually_all).2
  intro y hy
  let S := {s | f s=y ∧ v s≠0 ∧ HasDerivAt f (v s) s}
  have hS : S.Countable := regularHeightFibre_countable f v y
  have hNull : ∀ᵐ s ∂(volume : Measure ℝ), s∉S := by
    apply ae_iff.mpr
    change (volume : Measure ℝ) {s : ℝ | ¬ s∉S}=0
    have hE : {s : ℝ | ¬ s∉S}=S := by ext s; simp
    rw [hE]
    exact hS.measure_zero (volume : Measure ℝ)
  have hAe : ∀ᵐ s ∂volume.restrict U, s∉S := ae_restrict_of_ae hNull
  filter_upwards [hD,hAe] with s hs hNot
  intro h
  by_contra hv
  exact hNot ⟨h,hv,hs⟩

/-- A finite event list clipped to the real-abscissa range where
the horizontal slice construction has events. -/
def cauchyHorizontalEventExceptions (Y : Finset ℝ) (Xcut : ℝ) : Set ℂ :=
  {z | z.im ∈ Y ∧ z.re≤Xcut}

/-- Actual normal displacement with any nonzero orientation scale.
Only native height derivative and nonzero physical tangent are used. -/
theorem ae_cauchy_normal_misses_horizontal_events
    (γ v : ℝ→ℂ) (U : Set ℝ) (Y : Finset ℝ) (Xcut : ℝ)
    (hD : ∀ᵐ s ∂volume.restrict U, HasDerivAt (fun t => (γ t).im) (v s).im s)
    (hNonzero : ∀ᵐ s ∂volume.restrict U, v s≠0) :
    ∀ᵐ s ∂volume.restrict U, ∀ e : ℝ, e≠0 →
      ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        γ s+((e*h:ℝ):ℂ)*I*v s ∉ cauchyHorizontalEventExceptions Y Xcut := by
  have hZero := ae_regular_derivative_zero_at_event_height
    (fun t => (γ t).im) (fun t => (v t).im) U Y hD
  filter_upwards [hZero,hNonzero] with s hs hv
  intro e he
  let height (h : ℝ) := (γ s).im+(e*h)*(v s).re
  have hHeight (h : ℝ) : (γ s+((e*h:ℝ):ℂ)*I*v s).im=height h := by
    simp [height,Complex.add_im,Complex.mul_im,Complex.mul_re]
  have hLevel (y : ℝ) (hy : y∈Y) : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), height h≠y := by
    by_cases ha : (γ s).im=y
    · have hvI := hs y hy ha
      have hvR : (v s).re≠0 := by
        intro h
        apply hv
        exact Complex.ext h hvI
      have hPos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0<h := self_mem_nhdsWithin
      filter_upwards [hPos] with h hh
      intro hEq
      have hProd : (e*h)*(v s).re=0 := by
        change (γ s).im+(e*h)*(v s).re=y at hEq
        linarith only [hEq,ha]
      exact (mul_ne_zero (mul_ne_zero he hh.ne') hvR) hProd
    · have hC : Continuous height := continuous_const.add
        ((continuous_const.mul continuous_id).mul continuous_const)
      have hC₀ : ContinuousAt height (0:ℝ) := hC.continuousAt
      have hT : Tendsto height (𝓝[>] (0:ℝ)) (𝓝 ((γ s).im)) := by
        simpa only [height,mul_zero,zero_mul,add_zero] using
          hC₀.tendsto.mono_left nhdsWithin_le_nhds
      exact hT.eventually_ne ha
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y∈Y, height h≠y :=
    (Y.eventually_all).2 hLevel
  filter_upwards [hAll] with h hh
  intro hBad
  exact (hh _ hBad.1) (hHeight h).symm

/-- The ordinary avoidance also gives sequential avoidance on the
same given positive sequence for either sign and any native cell. -/
theorem ae_cauchy_normal_sequence_misses_horizontal_events
    (γ v : ℝ→ℂ) (U : Set ℝ) (Y : Finset ℝ) (Xcut : ℝ) (κ : ℕ→ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (hD : ∀ᵐ s ∂volume.restrict U, HasDerivAt (fun t => (γ t).im) (v s).im s)
    (hNonzero : ∀ᵐ s ∂volume.restrict U, v s≠0) :
    ∀ᵐ s ∂volume.restrict U, ∀ e : ℝ, e≠0 →
      ∀ᶠ n in atTop, γ s+((e*κ n:ℝ):ℂ)*I*v s ∉ cauchyHorizontalEventExceptions Y Xcut :=
  (ae_cauchy_normal_misses_horizontal_events γ v U Y Xcut hD hNonzero).mono
    (fun _ hs e he => hκ.eventually (hs e he))

theorem eventually_real_avoids_cauchyHorizontalEventExceptions (Y : Finset ℝ) (Xcut : ℝ) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ)∉cauchyHorizontalEventExceptions Y Xcut := by
  filter_upwards [eventually_gt_atTop Xcut] with x hx
  intro h
  exact (not_le_of_gt hx) (by simpa only [Complex.ofReal_re] using h.2)

end Nuttall.DeficitI
