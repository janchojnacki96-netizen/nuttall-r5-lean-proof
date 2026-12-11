import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIRightStripGlobalGraphRegular
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Fixed chart data for the literal upward physical Y₂ contour. Neither
cap requires differentiating through the seam or uniformity in q. -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripGlobalGraphRegular
noncomputable section

theorem physicalY2_closedZero_tangent_bounds {C E X : ℝ} (hE : 0 ≤ E)
    (hX : RightAnchor C E X) {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    0 < b ∧ ContinuousOn χ (Icc (-b) b) ∧
      (χ (-b) = a ∧ χ b = a) ∧
      (∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y) ∧
      ∃ M ≥ 1, (∀ y ∈ Icc (-b) b, ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M) ∧
        ∀ u v : ℝ, -b ≤ u → u ≤ v → v ≤ b →
          IntervalIntegrable (fun y => ((deriv χ y : ℝ) : ℂ)+I) volume u v := by
  intro a b χ
  have H := saddleParamDomain_inputs hE hp
  have hb : 0 < b := H.1.b_pos
  have haX : p 0 < X := by linarith only [H.2.1,hX.1,endpointRMax_pos C]
  refine ⟨hb,closedZeroCoordinate_continuousOn hE hX hp,⟨?_,?_⟩,?_,?_⟩
  · simpa only [a,b,χ,neg_one_mul] using
      closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (-1)
        (Or.inr rfl)
  · simpa only [a,b,χ,one_mul] using
      closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 1
        (Or.inl rfl)
  · intro y hy
    exact (closedZeroCoordinate_analyticAt H.1 haX (hX.2 _ hp) hy).differentiableAt.hasDerivAt
  obtain ⟨B,hB,B₂,hB₂,J⟩ := exists_uniform_closedZeroCoordinate_interior_jet hE hX
  let M₀ := max B (max |deriv χ (-b)| |deriv χ b|)
  let M := M₀ + 1
  have hM₀ : 0 ≤ M₀ := hB.le.trans (le_max_left _ _)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hcap (y : ℝ) (hy : y ∈ Icc (-b) b) : ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M := by
    have hj : |deriv χ y| ≤ M₀ := by
      rcases lt_or_eq_of_le hy.1 with hL | he
      · rcases lt_or_eq_of_le hy.2 with hR | he
        · exact (J hp y ⟨hL,hR⟩).2.1.trans (le_max_left _ _)
        · rw [he]
          exact (le_max_right _ _).trans (le_max_right _ _)
      · rw [← he]
        exact (le_max_left _ _).trans (le_max_right _ _)
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    dsimp [M]
    linarith
  refine ⟨M,hM,hcap,?_⟩
  intro u v hu huv hv
  have hm : Measurable (fun y => ((deriv χ y : ℝ) : ℂ)+I) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_deriv (𝕜 := ℝ) (F := ℝ) χ)).add measurable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv (by finiteness)]
  have hConst : IntegrableOn (fun _ : ℝ => M) (Icc u v) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv (by finiteness)).mp intervalIntegrable_const
  have hConst' : Integrable (fun _ : ℝ => M) (volume.restrict (Icc u v)) := hConst
  refine hConst'.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
  exact hcap y ⟨hu.trans hy.1,hy.2.trans hv⟩

theorem physicalY2_small_closed_height_interval {a b r : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hr : 0 < r) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b) = a ∧ χ b = a) (ε : Bool) :
    let c := if ε then b else -b
    let o := cartPoint a c
    ∃ s > 0, s < b ∧ ∀ y ∈ Icc (c-s) (c+s), physicalMomentPoint a b χ y ∈ ball o r := by
  intro c o
  have hγ := physicalMomentPoint_continuous hb hχ hends
  have htip : physicalMomentPoint a b χ c = o := by
    cases ε
    · simp [physicalMomentPoint,c,o]
    · simp [physicalMomentPoint,c,o]
  have hγc : ContinuousAt (physicalMomentPoint a b χ) c := hγ.continuousAt
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hγc r hr
  let s := min (b/2) (δ/2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsb : s < b := (min_le_left _ _).trans_lt (by linarith)
  have hsδ : s < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨s,hs,hsb,?_⟩
  intro y hy
  have hdy : dist y c < δ := by
    rw [Real.dist_eq]
    refine (abs_le.mpr ⟨?_,?_⟩).trans_lt hsδ
    · linarith [hy.1]
    · linarith [hy.2]
  rw [mem_ball,← htip]
  exact hnear hdy

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_closedZero_tangent_bounds
#print axioms Nuttall.DeficitI.physicalY2_small_closed_height_interval
