import Nuttall.DeficitIIFirstModeSpliceTestBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open scoped ComplexConjugate
noncomputable section

/-- Both conjugate saddle centers have quantitative clearance from the
exact native cells of a physical graph band between -b and b.  No
arclength budget, determinant, or normalization is used here. -/
theorem c102_native_graph_closed_source_pair_gap
    (stop : D10ActualStoppedContour)
    (right : Bool) (p : D8StoppedLipParent)
    (X : ℝ → ℝ) {lo hi b g : ℝ} (c : ℂ)
    (hCarrier : (stop.N right p).closedSource =
      graphPoint X '' Icc lo hi)
    (hLo : -b ≤ lo) (hHi : hi ≤ b)
    (hV : g ≤ c.im-b) :
    ∀ (k : Fin (stop.R right p).cells.count) v,
      v ∈ (d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,p),k⟩).closedSource →
      g ≤ ‖v-c‖ ∧ g ≤ ‖v-conj c‖ := by
  intro k v hv
  change v ∈ ((stop.R right p).cells.source k).closedSource at hv
  have hp := (stop.R right p).cells.source_subset_parent k hv
  rw [hCarrier] at hp
  obtain ⟨y,hy,rfl⟩ := hp
  have hym : (graphPoint X y).im = y := by simp [graphPoint,cartPoint]
  have h₁ := Complex.im_le_norm (c-graphPoint X y)
  rw [Complex.sub_im,hym,norm_sub_rev c (graphPoint X y)] at h₁
  have h₂ := Complex.im_le_norm (graphPoint X y-conj c)
  rw [Complex.sub_im,hym,Complex.conj_im] at h₂
  exact ⟨by linarith only [h₁,hV,hHi,hy.2],
    by linarith only [h₂,hV,hLo,hy.1]⟩

/-- The central band and both splice bands sit between the two
physical tip heights.  In combination with the exact native carrier
identities this feeds the same radius into both C94 disk tests. -/
theorem c102_central_and_splice_height_bounds
    (stop : D10ActualStoppedContour) {b : ℝ}
    (hLower : -b ≤ ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo stop ≤ c64CentralHi stop) :
    (-b ≤ c64CentralLo stop ∧ c64CentralHi stop ≤ b) ∧
    ∀ tip, -b ≤ c73SpliceLo stop tip ∧ c73SpliceHi stop tip ≤ b := by
  have hω := (d8AxisFixedWidth_admissible stop.Q).1
  have hLo : -b ≤ c64CentralLo stop := by
    unfold c64CentralLo
    linarith only [hLower,hω]
  have hHi : c64CentralHi stop ≤ b := by
    unfold c64CentralHi
    linarith only [hUpper,hω]
  refine ⟨⟨hLo,hHi⟩,?_⟩
  intro tip
  cases tip
  · constructor
    · simp only [c73SpliceLo,Bool.false_eq_true,if_false]
      linarith only [hLower,hω]
    · simpa only [c73SpliceHi,Bool.false_eq_true,if_false] using hOrder.trans hHi
  · constructor
    · simpa only [c73SpliceLo,if_true] using hLo.trans hOrder
    · simp only [c73SpliceHi,if_true]
      linarith only [hUpper,hω]

end
end Nuttall.DeficitII
