import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitIIFirstModeExactNativeCollarChildProbe

namespace Nuttall.DeficitII
open Complex Set MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open LensHorizontalOverlap LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- Turn and parallel child supports are the literal compact
arclength intervals of their own subdivision. -/
theorem firstMode_refined_radial_source_measure_lt_top
    (G : D10ActualStoppedContour)
    (tip right parallel : Bool) {Lc : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (hLiteral : (G.R right (.inl (tip,parallel))).StoppedRadialLiteral
      D (endpointLensUpper tip right) parallel ρ G.Q.c₁ G.Q.C₁ stop)
    (i : Fin (G.R right (.inl (tip,parallel))).cells.count) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,parallel)),i⟩
    (volume : Measure ℝ) (d10StoppedSource G.E G.N G.R j).support < ⊤ := by
  intro j
  change (volume : Measure ℝ) ((G.R right (.inl (tip,parallel))).cells.source i).support < ⊤
  rw [(hLiteral.nativeCell i).support]
  exact isCompact_Icc.measure_lt_top

/-- The actual collar is contained in the exact parent interval,
including both endpoints that are removed only in jump arguments. -/
theorem firstMode_refined_collar_source_measure_lt_top
    (G : D10ActualStoppedContour) (tip right : Bool)
    (i : Fin (d8StoppedArcParents G.E G.N G.R
      (.inl (tip,.inr (some (endpointLensUpper tip right))))).count) :
    let j : D8StoppedArcIndex G.E G.N G.R :=
      ⟨.inl (tip,.inr (some (endpointLensUpper tip right))),i⟩
    (volume : Measure ℝ) (d10StoppedSource G.E G.N G.R j).support < ⊤ := by
  intro j
  have hsub : (d10StoppedSource G.E G.N G.R j).support ⊆
      Icc 0 ((G.E tip).collar (endpointLensUpper tip right)).len := by
    intro s hs
    exact (firstMode_actual_native_collar_probes_eq_parent G tip right (fun _ => 1)
      (fun _ => d8StoppedLipParent_direction) i s hs).1
  exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top

end
end Nuttall.DeficitII
