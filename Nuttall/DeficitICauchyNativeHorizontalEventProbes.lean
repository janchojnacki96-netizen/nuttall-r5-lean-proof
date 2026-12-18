import Nuttall.DeficitICauchyHorizontalEventProbeAvoidance
import Nuttall.DeficitID10NativeBoundaryData

/-! Exact finite horizontal event avoidance in all literal native D10
coordinates. Each old frame uses its literal circle/collar/ray tangent;
each refined cell uses the existing translated short arclength chart.
No arbitrary differentiation of the zero-padded representatives. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false in
private theorem source_horizontal_event_probes
    (A : CauchyAnalyticSource) (γ v : ℝ→ℂ)
    (hp : EqOn A.point γ A.support) (hv : EqOn A.tangent v A.support)
    (hD : ∀ s∈A.support, HasDerivAt γ (v s) s)
    (hUnit : ∀ s∈A.support, ‖v s‖=1)
    (Y : Finset ℝ) (Xcut : ℝ) (κ : ℕ→ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    ∀ᵐ s ∂volume.restrict A.support, ∀ e : ℝ, e≠0 →
      ∀ᶠ n in atTop, A.point s+((e*κ n:ℝ):ℂ)*I*A.tangent s
        ∉ cauchyHorizontalEventExceptions Y Xcut := by
  have hS : ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support, s∈A.support :=
    ae_restrict_mem A.support_measurable
  have hDeriv : ∀ᵐ s ∂volume.restrict A.support, HasDerivAt (fun t => (γ t).im) (v s).im s := by
    filter_upwards [hS] with s hs
    change HasDerivAt (⇑Complex.imCLM ∘ γ) (v s).im s
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hD s hs)
  have hNonzero : ∀ᵐ s ∂volume.restrict A.support, v s≠0 := by
    filter_upwards [hS] with s hs
    exact norm_pos_iff.mp (by rw [hUnit s hs]; exact zero_lt_one)
  have hP := ae_cauchy_normal_sequence_misses_horizontal_events γ v A.support Y Xcut κ hκ hDeriv hNonzero
  filter_upwards [hS,hP] with s hs hStrue
  intro e he
  simpa only [hp hs,hv hs] using hStrue e he

theorem CauchyNativeParentArcCell.horizontal_event_probes
    {A : CauchyAnalyticSource} {γ v : ℝ→ℂ} {L a κ₀ ℓ : ℝ}
    (D : CauchyNativeParentArcCell A γ v L a κ₀ ℓ)
    (Y : Finset ℝ) (Xcut : ℝ) (κ : ℕ→ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    ∀ᵐ s ∂volume.restrict A.support, ∀ e : ℝ, e≠0 →
      ∀ᶠ n in atTop, A.point s+((e*κ n:ℝ):ℂ)*I*A.tangent s
        ∉ cauchyHorizontalEventExceptions Y Xcut :=
  source_horizontal_event_probes A _ _ D.point D.tangent
    (fun s hs => D.shortData.curveDeriv s (D.support ▸ hs))
    (fun s hs => D.shortData.unit s (D.support ▸ hs)) Y Xcut κ hκ

theorem CauchyLensEndpointAssemblyData.horizontal_event_probes
    (E : CauchyLensEndpointAssemblyData) (i : CauchyLensEndpointPiece)
    (Y : Finset ℝ) (Xcut : ℝ) (κ : ℕ→ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let A := E.analyticSource i
    ∀ᵐ s ∂volume.restrict A.support, ∀ e : ℝ, e≠0 →
      ∀ᶠ n in atTop, A.point s+((e*κ n:ℝ):ℂ)*I*A.tangent s
        ∉ cauchyHorizontalEventExceptions Y Xcut := by
  intro A
  change ∀ᵐ s ∂volume.restrict (E.analyticSource i).support, ∀ e : ℝ, e≠0 →
    ∀ᶠ n in atTop, (E.analyticSource i).point s+((e*κ n:ℝ):ℂ)*I*(E.analyticSource i).tangent s
      ∉ cauchyHorizontalEventExceptions Y Xcut
  refine source_horizontal_event_probes (E.analyticSource i) (E.point i) (E.velocity i)
    (by rw [E.analyticSource_support]; exact E.analyticSource_point i)
    (by rw [E.analyticSource_support]; exact E.analyticSource_tangent i) ?_ ?_ Y Xcut κ hκ
  · intro s hs
    rw [E.analyticSource_support] at hs
    rcases i with k|k
    · exact (E.cellFinite k).tangent s hs
    · cases k with
      | none => exact cauchyCircleOutRay_hasDerivAt E.chart.tip E.o E.ρ s
      | some j => exact (E.collar j).finiteData.tangent s hs
  · intro s hs
    rw [E.analyticSource_support] at hs
    rcases i with k|k
    · exact (E.cellFinite k).tangent_unit s hs
    · cases k with
      | none => exact E.o_unit
      | some j => exact (E.collar j).finiteData.tangent_unit s hs

/-- Exact same native labels, both signs and the common sequence in D.
There is no separate per-arc reparameterized sequence. -/
theorem D10NativeBoundaryData.normal_probes_miss_horizontal_events
    {E : Bool→CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ→D8Row}
    (D : D10NativeBoundaryData E N R q ρ b Sasm H)
    (Y : Finset ℝ) (Xcut : ℝ) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
        d10StoppedProbe D.circle D.kind τ (D.κ n) i s
          ∉ cauchyHorizontalEventExceptions Y Xcut := by
  intro i
  have hNative : ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ e : ℝ, e≠0 → ∀ᶠ n in atTop,
        (d10StoppedSource E N R i).point s+((e*D.κ n:ℝ):ℂ)*I*
          (d10StoppedSource E N R i).tangent s ∉ cauchyHorizontalEventExceptions Y Xcut := by
    rcases i with ⟨a,k⟩
    cases a with
    | inl p =>
      rcases p with ⟨tip,j⟩
      exact (E tip).horizontal_event_probes j Y Xcut D.κ D.hκ
    | inr p =>
      rcases p with ⟨bank,j⟩
      exact ((R bank j).chart k).horizontal_event_probes Y Xcut D.κ D.hκ
  filter_upwards [hNative] with s hs
  intro τ hτ
  have he := d8StoppedContourOrientation_sign D.circle D.kind D.hCircle i.1
  have he' : d10StoppedOrientation D.circle D.kind i≠0 := by
    change d8StoppedContourOrientation D.circle D.kind i.1≠0
    rcases he with hh|hh <;> rw [hh] <;> norm_num
  have ht' : τ≠0 := by rcases hτ with hh|hh <;> rw [hh] <;> norm_num
  exact hs (d10StoppedOrientation D.circle D.kind i*τ) (mul_ne_zero he' ht')

end Nuttall.DeficitI
