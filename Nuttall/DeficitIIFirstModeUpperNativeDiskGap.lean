import Nuttall.DeficitIIFirstModeNativeMiddlePairClearance
import Nuttall.DeficitIIFirstModeNativeRayClearance
import Nuttall.DeficitIIFirstModeNativeTestPartition
import Nuttall.DeficitIIFirstModeCircleTestBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensHorizontalOverlap
noncomputable section

/-- Assemble the exact C94 half-gap on the physical upper saddle disk
using the original C74 cell index.  Circles use C63, both unbounded
rays use the horizontal shift, and the graph bands use C102.  The
four explicitly named short/parallel inputs are the native clearance
outputs (not nonvanishing of the denominator). -/
theorem c103_upper_native_all_support_gap
    (stop : D10ActualStoppedContour)
    {e B a b : ℝ} (c : ℂ) (circle : Bool → ℝ)
    (he : 0 < e) (hB : 0 < B) (χ : ℝ → ℝ)
    (g : Bool → Bool → ℝ → ℝ)
    (hCircle : C63CircleTestBudget stop e B c circle)
    (hTip : ∀ tip, (stop.E tip).chart.tip.re = a)
    (hOut : ∀ tip, (stop.E tip).o = if tip then I else -I)
    (hShift : (3/2:ℝ)*B^2*e^3 ≤ c.re-a)
    (hVertical : (5/7:ℝ)*B^2*e^2 ≤ c.im-b)
    (heSmall : e ≤ 1/48)
    (hLower : -b ≤ ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im)
    (hUpper : ((stop.E true).chart.Z (-(stop.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo stop ≤ c64CentralHi stop)
    (hCentral : ∀ right, (stop.N right (.inr none)).closedSource =
      graphPoint (fun y => χ y+sideSign right*e^8) ''
        Icc (c64CentralLo stop) (c64CentralHi stop))
    (hSplice : ∀ right tip, (stop.N right (.inr (some tip))).closedSource =
      graphPoint (g right tip) '' Icc (c73SpliceLo stop tip) (c73SpliceHi stop tip))
    (hShortU : ∀ (j : C74FamilyIndex stop .upperShort) t,
      t ∈ (d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .upperShort j)).support →
      B^2*e^2/4 ≤ ‖(d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .upperShort j)).point t-c‖)
    (hParU : ∀ (j : C74FamilyIndex stop .upperParallel) t,
      t ∈ (d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .upperParallel j)).support →
      B^2*e^2/4 ≤ ‖(d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .upperParallel j)).point t-c‖)
    (hShortL : ∀ (j : C74FamilyIndex stop .lowerShort) t,
      t ∈ (d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .lowerShort j)).support →
      2 ≤ ‖(d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .lowerShort j)).point t-c‖)
    (hParL : ∀ (j : C74FamilyIndex stop .lowerParallel) t,
      t ∈ (d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .lowerParallel j)).support →
      b ≤ ‖(d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop .lowerParallel j)).point t-c‖)
    (hSmallL : B^2*e^3/2 ≤ min 2 b) :
    let A := d10StoppedSource stop.E stop.N stop.R
    ∀ i t, t ∈ (A i).support → 2*(B^2*e^3/4) ≤ ‖(A i).point t-c‖ := by
  intro A
  have he2 : 0 ≤ B^2*e^2 := by positivity
  have he3 : 0 ≤ B^2*e^3 := by positivity
  have hs := mul_le_mul_of_nonneg_right heSmall he2
  have hU : 2*(B^2*e^3/4) ≤ B^2*e^2/4 := by nlinarith only [hs,he2]
  have hL₁ : 2*(B^2*e^3/4) ≤ 2 := by
    linarith only [hSmallL.trans (min_le_left (2:ℝ) b)]
  have hL₂ : 2*(B^2*e^3/4) ≤ b := by
    linarith only [hSmallL.trans (min_le_right (2:ℝ) b)]
  have hX : 2*(B^2*e^3/4) ≤ c.re-a := by linarith only [hShift,he3]
  have hY : 2*(B^2*e^3/4) ≤ c.im-b := by nlinarith only [hs,he2,hVertical]
  obtain ⟨⟨hcLo,hcHi⟩,hp⟩ := c102_central_and_splice_height_bounds stop hLower hUpper hOrder
  have hCell (f : C74Family) (j : C74FamilyIndex stop f) (t : ℝ)
      (ht : t ∈ (A (c74NativeIndex stop f j)).support) :
      2*(B^2*e^3/4) ≤ ‖(A (c74NativeIndex stop f j)).point t-c‖ := by
    have hm : (A (c74NativeIndex stop f j)).point t ∈
        (A (c74NativeIndex stop f j)).closedSource :=
      subset_closure ⟨t,ht,rfl⟩
    cases f with
    | circle =>
        have hg := hCircle.1 j _ hm
        linarith only [hg,he3]
    | ray =>
        exact c101_native_ray_closed_source_gap stop j c (hTip j) (hOut j) hX _ hm
    | upperShort => exact hU.trans (hShortU j t ht)
    | lowerShort => exact hL₁.trans (hShortL j t ht)
    | upperParallel => exact hU.trans (hParU j t ht)
    | lowerParallel => exact hL₂.trans (hParL j t ht)
    | splice =>
        obtain ⟨⟨right,tip⟩,k⟩ := j
        exact (c102_native_graph_closed_source_pair_gap stop right (.inr (some tip))
          (g right tip) c (hSplice right tip) (hp tip).1 (hp tip).2 hY k _ hm).1
    | central =>
        obtain ⟨right,k⟩ := j
        exact (c102_native_graph_closed_source_pair_gap stop right (.inr none)
          (fun y => χ y+sideSign right*e^8) c (hCentral right) hcLo hcHi hY k _ hm).1
  intro i t ht
  let j := (c74NativeEquiv stop).symm i
  have hj : c74NativeIndex stop j.1 j.2 = i :=
    (c74NativeEquiv stop).apply_symm_apply i
  exact hj ▸ hCell j.1 j.2 t (hj.symm ▸ ht)

end
end Nuttall.DeficitII
