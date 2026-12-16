import Nuttall.DeficitIIFirstModeGrowingSquareDecay

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open PhysicalCutClearance CurvedRoot
open scoped Interval
noncomputable section

/-- On the exact growing square, the existing far-field bound on the
physical numerator supplies integrability as soon as the four traces
are almost-everywhere measurable. This uses actual pointwise bounds,
not a bound on a possibly undefined integral. -/
theorem firstMode_outer_square_intervalIntegrable
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (pole : ℂ) (B : ℝ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ,
      z ∉ range (physicalMomentPoint a b χ) → ‖H z‖ ≤ B) :
    let k := fun z : ℂ => H z/(z-pole)
    (∀ᶠ T : ℝ in atTop,
      let μ := volume.restrict (Ι (-T) T)
      AEStronglyMeasurable (fun x => k (cartPoint x (-T))) μ ∧
      AEStronglyMeasurable (fun y => k (cartPoint T y)*I) μ ∧
      AEStronglyMeasurable (fun x => k (cartPoint x T)) μ ∧
      AEStronglyMeasurable (fun y => k (cartPoint (-T) y)*I) μ) →
    ∀ᶠ T : ℝ in atTop,
      IntervalIntegrable (fun x => k (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => k (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint (-T) y)*I) volume (-T) T := by
  intro k hm
  filter_upwards [hm,firstMode_outer_square_edge_bounds H pole B HK hEnds hFar] with T ht hb
  have h (g : ℝ → ℂ) (hg : AEStronglyMeasurable g (volume.restrict (Ι (-T) T)))
      (hG : ∀ᵐ t ∂volume, t∈Ι (-T) T → ‖g t‖≤2*B/T) :
      IntervalIntegrable g volume (-T) T := by
    have hc : IntervalIntegrable (fun _ : ℝ => (2*B/T:ℝ)) volume (-T) T :=
      continuous_const.intervalIntegrable _ _
    exact hc.mono_fun' hg ((ae_restrict_iff' measurableSet_uIoc).2 hG)
  exact ⟨h _ ht.1 hb.1,h _ ht.2.1 hb.2.1,h _ ht.2.2.1 hb.2.2.1,h _ ht.2.2.2 hb.2.2.2⟩

end
end Nuttall.DeficitII
