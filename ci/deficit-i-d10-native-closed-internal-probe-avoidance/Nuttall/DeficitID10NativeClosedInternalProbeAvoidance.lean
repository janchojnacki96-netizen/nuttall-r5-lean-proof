import Nuttall.DeficitID10NativeBoundaryData

/-! Closed internal exceptional curves do not acquire Cauchy blocks.
Finite physical contacts with each actual native source suffice for
a.e. signed normal probes to miss the internal exceptional curves.
This is independent of finite horizontal event avoidance and works
with the same one sequence on both banks. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem D10NativeBoundaryData.normal_probes_miss_closed_internal_of_finite_contacts
    {E : Bool→CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ→D8Row}
    (D : D10NativeBoundaryData E N R q ρ b Sasm H)
    {J : Set ℂ} (hJ : IsClosed J)
    (hContact : ∀ i, ((d10StoppedSource E N R i).closedSource ∩ J).Finite) :
    ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
        d10StoppedProbe D.circle D.kind τ (D.κ n) i s∉J := by
  intro i
  let A := d10StoppedSource E N R i
  have hInj : InjOn A.point A.support :=
    (d8StoppedArcParents E N R i.1).injective i.2
  have hA := A.ae_closedSource_diff_finite_nodes (hContact i) hInj
  filter_upwards [hA] with s hs
  have hz : A.point s∉J := fun h => hs.2 ⟨hs.1,h⟩
  intro τ hτ
  let P (h : ℝ) := d10StoppedProbe D.circle D.kind τ h i s
  have hP0 : P 0=A.point s := by simp [P,d10StoppedProbe,A]
  have hP : Continuous P := by
    change Continuous (fun h : ℝ => A.point s+
      (((d10StoppedOrientation D.circle D.kind i*τ)*h:ℝ):ℂ)*I*A.tangent s)
    exact continuous_const.add
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const).mul continuous_const)
  have hPC : ContinuousAt P (0:ℝ) := hP.continuousAt
  have hT : Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (A.point s)) := by
    simpa only [hP0] using hPC.tendsto.mono_left nhdsWithin_le_nhds
  have hMiss := (hT.comp D.hκ).eventually (hJ.isOpen_compl.mem_nhds hz)
  exact hMiss

end Nuttall.DeficitI
