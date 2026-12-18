import Nuttall.DeficitID10NativeClosedInternalProbeAvoidance

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- Move native normal probes to the augmented domain without changing
their orientation, step parameter or source. Closed exceptional curves
with finite contact on each native arc introduce no new jump blocks. -/
theorem firstMode_normal_probes_miss_larger_carrier_of_ae_clearance
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    {native J aug : Set ℂ} (hSub : aug ⊆ native ∪ J) (hJ : IsClosed J)
    (hClear : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      (d10StoppedSource E N R i).point s ∉ J)
    (hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ native) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ aug := by
  intro i
  let A := d10StoppedSource E N R i
  filter_upwards [hClear i,hMiss i] with s hz hN
  intro τ hτ
  let P (h : ℝ) := d10StoppedProbe circle kind τ h i s
  have hP0 : P 0=A.point s := by simp [P,d10StoppedProbe,A]
  have hP : Continuous P := by
    change Continuous (fun h : ℝ => A.point s+
      (((d10StoppedOrientation circle kind i*τ)*h:ℝ):ℂ)*I*A.tangent s)
    exact continuous_const.add
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const).mul continuous_const)
  have hT : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (A.point s)) := by
    rw [← hP0]
    have ht : Tendsto P (𝓝 (0 : ℝ)) (𝓝 (P 0)) := hP.continuousAt.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  filter_upwards [hN τ hτ,hT.eventually (hJ.isOpen_compl.mem_nhds hz)] with h hn hj
  intro hMem
  rcases hSub hMem with hm|hm
  · exact hn hm
  · exact hj hm

/-- Finite contacts give the same clearance as before. -/
theorem firstMode_normal_probes_miss_larger_carrier
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    {native J aug : Set ℂ} (hSub : aug ⊆ native ∪ J) (hJ : IsClosed J)
    (hContact : ∀ i, ((d10StoppedSource E N R i).closedSource ∩ J).Finite)
    (hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ native) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        d10StoppedProbe circle kind τ h i s ∉ aug := by
  apply firstMode_normal_probes_miss_larger_carrier_of_ae_clearance circle kind hSub hJ ?_ hMiss
  intro i
  let A := d10StoppedSource E N R i
  have hInj : InjOn A.point A.support :=
    (d8StoppedArcParents E N R i.1).injective i.2
  exact (A.ae_closedSource_diff_finite_nodes (hContact i) hInj).mono
    (fun s hs h => hs.2 ⟨hs.1,h⟩)

end
end Nuttall.DeficitII
