import Nuttall.DeficitIIFirstModeNativeRepresentationLimitPole
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set MeasureTheory Filter TruncatedDeformation
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
noncomputable section

/-- Finite physical event marks do not obstruct evaluation at a
pole outside the closed augmented carrier. Approach it vertically
from above, retaining the exact native support and jump density. -/
theorem firstMode_native_representation_at_marked_height
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (H : ℂ → D8Row)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) {δ : ℝ}
    (k : Fin 2) {z : ℂ} {carrier : Set ℂ} (hClosed : IsClosed carrier)
    (hz : z ∉ carrier) (marks : Finset ℝ)
    (hH : ContinuousAt (fun w => (H w).ofLp k) z) :
    let A := d10StoppedSource E M R
    let J := fun w => ∑ i, ∫ s in (A i).support,
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind i:ℂ) *
        ((A i).tangent s/((A i).point s-w))) * (d8RowMul (Hminus i s) (Δ i s)).ofLp k
    (∀ i, (A i).closedSource ⊆ carrier) →
    (∀ i, MemLp (Hminus i) 2 ((volume : Measure ℝ).restrict (A i).support)) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ‖Δ i s‖ ≤ δ) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
    (∀ w ∉ carrier, w.im ∉ marks → (H w).ofLp k = J w) → (H z).ofLp k = J z := by
  intro A J hCover hTrace hΔ hMeas hGood
  let v := fun t : ℝ => cartPoint z.re t
  let F : Filter ℝ := 𝓝[>] z.im
  let l := Filter.map v F
  haveI : F.NeBot := by dsimp [F]; infer_instance
  haveI : l.NeBot := by dsimp [l]; infer_instance
  have hVz : v z.im = z := by
    apply Complex.ext
    · exact cartPoint_re _ _
    · exact cartPoint_im _ _
  have hV : Continuous v := by
    unfold v cartPoint
    fun_prop
  have hv : Tendsto v F (𝓝 z) := by
    rw [← hVz]
    exact (hV.continuousAt : ContinuousAt v z.im).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ∀ᶠ t in F, v t ∉ carrier := hv.eventually (hClosed.isOpen_compl.mem_nhds hz)
  have hcMarks : IsClosed ((↑(marks.erase z.im) : Set ℝ)) := (marks.erase z.im).finite_toSet.isClosed
  have hErase : z.im ∉ (↑(marks.erase z.im) : Set ℝ) := by simp
  have hAway : ∀ᶠ t in F, t ∉ (↑(marks.erase z.im) : Set ℝ) :=
    nhdsWithin_le_nhds (hcMarks.isOpen_compl.mem_nhds hErase)
  have hAbove : ∀ᶠ t in F, z.im < t := self_mem_nhdsWithin
  have hEq : ∀ᶠ w in l, (H w).ofLp k = J w := by
    change ∀ᶠ t in F, (H (v t)).ofLp k = J (v t)
    filter_upwards [hc,hAway,hAbove] with t ht htM htZ
    apply hGood _ ht
    rw [show (v t).im = t from cartPoint_im _ _]
    intro hmark
    exact htM (Finset.mem_erase.mpr ⟨ne_of_gt htZ,hmark⟩)
  have hNative : z ∉ ⋃ i, (A i).closedSource := by
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact hz (hCover i hi)
  exact firstMode_native_representation_at_limit_pole E M R H circle kind Hminus Δ k hv hH
    hNative hTrace hΔ hMeas hEq

end
end Nuttall.DeficitII
