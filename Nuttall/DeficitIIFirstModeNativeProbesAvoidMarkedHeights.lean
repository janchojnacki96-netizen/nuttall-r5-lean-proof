import Nuttall.DeficitIIFirstModeActualSignedNativeHeightFibres
import Nuttall.DeficitIIFirstModePhysicalLipsAvoidMarkedCutAE
import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Adding finitely many horizontal exceptional lines to the excluded
carrier does not alter the almost-everywhere physical normal probes.
At a regular base parameter the whole sufficiently short normal
already misses those lines, before any choice of probe sequence. -/
theorem firstMode_native_probes_avoid_marked_height_extension
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (F : Set ℂ) (marks : Finset ℝ) :
    let A := d10StoppedSource G.E G.N G.R
    (∀ i, ((A i).support ∩ (fun s => ((A i).point s).im) ⁻¹' (marks : Set ℝ)).Finite) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 →
        ∀ᶠ v in 𝓝[>] (0:ℝ), d10StoppedProbe circle kind τ v i s ∉ F) →
    ∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 →
        ∀ᶠ v in 𝓝[>] (0:ℝ),
          d10StoppedProbe circle kind τ v i s ∉ F ∪ Complex.im ⁻¹' (marks : Set ℝ) := by
  intro A hFinite hAvoid i
  let bad := (A i).support ∩ (fun s => ((A i).point s).im) ⁻¹' (marks : Set ℝ)
  have hFin : bad.Finite := hFinite i
  have hZero : (volume : Measure ℝ) bad = 0 := by
    first | exact hFin.measure_zero _ | exact hFin.countable.measure_zero _
  have hAway₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ bad := by
    rw [ae_iff]
    have heq : {a : ℝ | a ∈ bad} = bad := Set.ext (fun _ => Iff.rfl)
    simpa only [not_not,heq] using hZero
  have hMeas := (A i).support_measurable
  have hAway : ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support, s ∉ bad :=
    (ae_restrict_iff' hMeas).mpr (hAway₀.mono fun _ h _ => h)
  filter_upwards [ae_restrict_mem hMeas,hAway,hAvoid i] with s hs hN hP
  intro τ hτ
  have hMark : ((A i).point s).im ∉ (marks : Set ℝ) := fun h => hN ⟨hs,h⟩
  let g := fun v : ℝ => (d10StoppedProbe circle kind τ v i s).im
  have hg : Continuous g := by
    unfold g d10StoppedProbe
    unfold openedLipPhysicalNormal
    fun_prop
  have hg₀ : g 0 = ((A i).point s).im := by
    simp [g,d10StoppedProbe,openedLipPhysicalNormal,A]
  have hO : IsOpen ((marks : Set ℝ)ᶜ) := marks.finite_toSet.isClosed.isOpen_compl
  have hNear : ∀ᶠ v in 𝓝[>] (0:ℝ), g v ∉ (marks : Set ℝ) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hO.mem_nhds (by simpa only [hg₀] using hMark))
  filter_upwards [hNear,hP τ hτ] with v hv hF
  exact fun h => h.elim hF hv

end
end Nuttall.DeficitII
