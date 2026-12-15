import Nuttall.DeficitIIFirstModeUpperNativeDiskGap
import Nuttall.DeficitIIFirstModeUpperCollarGeometry
import Nuttall.DeficitIIFirstModeUpperParallelTestBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

/-- Produce the two C103 upper native inputs from the literal radial
and collar construction. Both are proved on the closed physical cells;
the parallel result uses the arclength bound on the same parent. -/
theorem c104_upper_native_short_and_parallel_closed_gap
    (stop : D10ActualStoppedContour)
    {e lam B dlo dhi : ℝ} (S : TempoA16Saddle e lam) (z : ℂ)
    (turnCut parallelCut : Bool → ℝ)
    {FU Fc₁ Fc₂ : ℂ → ℂ}
    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU stop.Q.R stop.Q.S dlo dhi stop.Q.K)
    (C : Chart stop.Q (stop.E true).chart.tip
      (stop.F true) Fc₁ Fc₂ U.Z U.Z₁ 1)
    (he : 0 < e) (hB : 0 < B) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hRadius : (stop.E true).ρ = e^8)
    (hTip : (stop.E true).chart.tip = cartPoint S.a S.b)
    (hρadm : e^8 ∈ Ioc 0 stop.Q.ρmax)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hChartR : (stop.E true).chart.R = stop.Q.S)
    (hChartZ : (stop.E true).chart.Z = U.Z)
    (hCE : (stop.E true).C = max 1 ((9/8:ℝ)*‖U.Z₁ 0‖*stop.Q.C₁))
    (hCollarStop : ∀ j : Bool, ((stop.E true).collar j).stop = stop.Q.C₁*e^8)
    (hTurn : ∀ right, (stop.R right (.inl (true,false))).StoppedRadialLiteral
      U (endpointLensUpper true right) false (stop.E true).ρ stop.Q.c₁ stop.Q.C₁ (turnCut right))
    (hPar : ∀ right, (stop.R right (.inl (true,true))).StoppedRadialLiteral
      U (endpointLensUpper true right) true (stop.E true).ρ stop.Q.c₁ stop.Q.C₁ (parallelCut right))
    (hStop : ∀ right, 2*(stop.Q.C₁*e^8) ≤ parallelCut right)
    (hStopS : ∀ right, parallelCut right < stop.Q.S)
    (hVertical : (B^2/2)*e^2 ≤ (c18W S.a S.b z).im-S.b)
    (hScale : 2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :
    let A := d10StoppedSource stop.E stop.N stop.R
    let w := c18W S.a S.b z
    (∀ (j : C74FamilyIndex stop .upperShort) v,
      v ∈ (A (c74NativeIndex stop .upperShort j)).closedSource → B^2*e^2/4 ≤ ‖v-w‖) ∧
    (∀ (j : C74FamilyIndex stop .upperParallel) v,
      v ∈ (A (c74NativeIndex stop .upperParallel j)).closedSource → B^2*e^2/4 ≤ ‖v-w‖) := by
  intro A w
  have hCoeff : 0 ≤ stop.Q.my/d8LensTurnSpeedCap dlo := by
    apply div_nonneg stop.Q.my_pos.le
    unfold d8LensTurnSpeedCap
    positivity
  have hδ : B^2*e^2/4 = (B^2/4)*e^2 := by ring
  rw [hδ]
  constructor
  · intro j v hv
    rcases j with ⟨right,k⟩|j
    · have h := c68_native_upper_turn_geometry
        (B := B) (E := turnCut right) stop S z right U C
        hB he hdlo hdhi hRadius hTip hρadm hSmall (hTurn right) hVertical hScale
      exact h.2.2.2.1 k v hv
    · have h := c69_native_upper_collar_geometry
        (B := B) stop S z U C he hB hRadius hTip hChartR hChartZ hCE
        hCollarStop hVertical hScale
      exact h.2.2.2.2.1 j v hv
  · rintro ⟨right,k⟩ v hv
    let R := stop.R right (.inl (true,true))
    change v ∈ (R.cells.source k).closedSource at hv
    have hm := R.cells.source_subset_parent k hv
    rw [← R.parentCarrier] at hm
    obtain ⟨t,ht,rfl⟩ := hm
    have h := c65_native_upper_parallel_clearance
      (B := B) (E := parallelCut right) stop S z right U C he hB hdlo hdhi
      hRadius hTip hSmall (hStop right) (hStopS right) (hPar right) hVertical hScale
    refine le_trans ?_ (h.2.1 t ht)
    exact le_add_of_nonneg_right (mul_nonneg hCoeff ht.1)

end
end Nuttall.DeficitII
