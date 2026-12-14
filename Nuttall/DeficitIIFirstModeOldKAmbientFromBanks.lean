import Nuttall.DeficitIIFirstModeOldKOuterCancellation
import Nuttall.DeficitIIFirstModeOldKInsideTransfer
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open scoped Topology
noncomputable section

/-- At a strict interior point of the old cut the two ordinary bank
limits bound the same row off the original source in an ambient
neighbourhood. Nothing is asserted about the selector on the cut. -/
theorem firstMode_oldK_ambient_bound_of_ordinary_banks
    (H : ℂ→ℂ) {a b y : ℝ} {χ : ℝ→ℝ}
    (hy : y∈Ioo (-b) b) (hRight : a<χ y)
    (hEnds : χ (-b)=a ∧ χ b=a) {vW vE : ℂ} :
    let k := cartPoint (χ y) y
    Tendsto H (𝓝[betweenCuts a b χ] k) (𝓝 vW) →
    Tendsto H (𝓝[rightPatch a b χ] k) (𝓝 vE) →
    ∃ B≥0, ∀ᶠ z in 𝓝 k, z∉range (physicalMomentPoint a b χ) → ‖H z‖≤B := by
  intro k hW hE
  have hw : ∀ᶠ z in 𝓝 k, z∈betweenCuts a b χ → ‖H z‖≤‖vW‖+1 := by
    apply eventually_nhdsWithin_iff.mp
    exact (hW.norm.eventually (Iio_mem_nhds (by linarith))).mono (fun _ hz => hz.le)
  have he : ∀ᶠ z in 𝓝 k, z∈rightPatch a b χ → ‖H z‖≤‖vE‖+1 := by
    apply eventually_nhdsWithin_iff.mp
    exact (hE.norm.eventually (Iio_mem_nhds (by linarith))).mono (fun _ hz => hz.le)
  have hi : ∀ᶠ z : ℂ in 𝓝 k, z.im∈Ioo (-b) b := by
    apply Complex.continuous_im.continuousAt.eventually
    exact isOpen_Ioo.mem_nhds (by simpa only [k,cartPoint_im] using hy)
  have hr : ∀ᶠ z : ℂ in 𝓝 k, a<z.re := by
    apply Complex.continuous_re.continuousAt.eventually
    exact Ioi_mem_nhds (by simpa only [k,cartPoint_re] using hRight)
  let B := max (‖vW‖+1) (‖vE‖+1)
  have hB : 0≤B := (show 0≤‖vW‖+1 by positivity).trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  filter_upwards [hw,he,hi,hr] with z hWest hEast hIm hRe
  intro hOff
  have hNe : z.re≠χ z.im := by
    intro heq
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl ⟨Ioo_subset_Icc_self hIm,heq⟩
  rcases lt_or_gt_of_ne hNe with hL|hR
  · exact (hWest ⟨hIm,hRe,hL⟩).trans (le_max_left _ _)
  · exact (hEast ⟨hIm,hRe,hR⟩).trans (le_max_right _ _)

/-- Apply the ambient bound to the exact stopped row, as soon as its
actual left and right bank limits have been produced inside or outside
an Airy disk. This applies also at the real interior cut height. -/
theorem firstMode_stopped_H_oldK_ambient_of_same_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ} (c : Fin p→ℂ)
    {a b u h R lam d ε ρ y : ℝ} {χ : ℝ→ℝ}
    (ell : ℂ) (hy : y∈Ioo (-b) b) (hRight : a<χ y)
    (hEnds : χ (-b)=a ∧ χ b=a) (j : Fin 2) :
    let k := cartPoint (χ y) y
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell
    (∃ v : Fin 2→ℂ,
      Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] k) (𝓝 v)) →
    ∃ B≥0, ∀ᶠ z in 𝓝 k, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤B := by
  intro k H hB
  obtain ⟨v,hW,hE⟩ := hB
  have hEv : ContinuousAt (fun v : Fin 2→ℂ => v j) v :=
    (continuous_apply j).continuousAt
  exact firstMode_oldK_ambient_bound_of_ordinary_banks (fun z => (H z).ofLp j)
    hy hRight hEnds (hEv.tendsto.comp hW) (hEv.tendsto.comp hE)

end
end Nuttall.DeficitII
