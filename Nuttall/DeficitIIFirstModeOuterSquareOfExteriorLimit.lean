import Nuttall.DeficitIIFirstModeOuterSquareMeasurable
import Nuttall.DeficitIIFirstModeSquareConstantResidue

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open PhysicalCutClearance CurvedRoot
open scoped Topology Interval
noncomputable section

/-- A finite exterior limit supplies a bound for the raw row and
vanishing flux for its centered version. Ordinary continuity away from
the source and the real axis supplies measurability on each side.
These are exactly the two outer-square inputs of C115. -/
theorem firstMode_outer_square_conditions_of_exterior_limit
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (v pole : ℂ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ range (physicalMomentPoint a b χ) →
      z.im ≠ 0 → ContinuousAt H z)
    (hLim : Tendsto H (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ)) (𝓝 v)) :
    let k := fun z : ℂ => H z/(z-pole)
    Tendsto (c113SquareFlux (fun z => H z-v) pole) atTop (𝓝 0) ∧
    (∀ᶠ T : ℝ in atTop,
      IntervalIntegrable (fun x => k (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => k (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint (-T) y)*I) volume (-T) T) := by
  intro k
  have he (B : ℝ) (hB : 0 < B) :
      ∀ᶠ z : ℂ in cocompact ℂ, z ∉ range (physicalMomentPoint a b χ) → ‖H z-v‖≤B := by
    have hc : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ),
        ‖H z-v‖ < B := by
      simpa only [Metric.mem_ball,dist_eq_norm] using hLim.eventually (Metric.ball_mem_nhds v hB)
    exact Filter.eventually_inf_principal.mp (hc.mono fun _ hz => hz.le)
  have hB : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ range (physicalMomentPoint a b χ) →
      ‖H z‖≤1+‖v‖ := by
    filter_upwards [he 1 zero_lt_one] with z hz hs
    calc
      ‖H z‖ ≤ ‖H z-v‖+‖v‖ := by simpa only [sub_add_cancel] using norm_add_le (H z-v) v
      _ ≤ 1+‖v‖ := add_le_add_right (hz hs) _
  constructor
  · exact firstMode_outer_square_flux_tendsto_zero_of_small (fun z => H z-v) pole HK hEnds he
  · apply firstMode_outer_square_intervalIntegrable H pole (1+‖v‖) HK hEnds hB
    filter_upwards [firstMode_outer_square_measurable_of_far_continuity H pole HK hEnds hFar] with T ht
    exact ⟨ht.1.aestronglyMeasurable,ht.2.1.aestronglyMeasurable,
      ht.2.2.1.aestronglyMeasurable,ht.2.2.2.aestronglyMeasurable⟩

end
end Nuttall.DeficitII
