import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Nuttall.DeficitILensPhysicalOrientation

/-! At the actual selected straight collar, the local physical probe
has exactly the assembled native point, unit tangent and orientation.
The finite-contact schedule yields avoidance of the entire assembled
contour, not only of the pre-deformation moment source. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

namespace Nuttall.DeficitI

abbrev d8NativeStoppedCollarIndex {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (tip right : Bool) : D8StoppedArcIndex E M R :=
  ⟨.inl (tip,.inr (some (endpointLensUpper tip right))),(0:Fin 1)⟩

set_option maxHeartbeats 700000 in
theorem d8NativeStoppedCollar_parameter_receipt {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (tip right : Bool) :
    let j := endpointLensUpper tip right
    let P := (E tip).collar j
    let k := d8NativeStoppedCollarIndex E M R tip right
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) k
    let e := d8StoppedContourOrientation circle kind k.1
    A.support = Icc 0 P.len ∧ EqOn A.point P.point (Icc 0 P.len) ∧
      EqOn A.tangent P.velocity (Icc 0 P.len) ∧ e = (if tip then -1 else 1) := by
  intro j P k A e
  have hA : A = (E tip).analyticSource (.inr (some j)) := rfl
  refine ⟨?_,?_,?_,rfl⟩
  · rw [hA,(E tip).analyticSource_support]
    rfl
  · rw [hA]
    exact (E tip).analyticSource_point (.inr (some j))
  · rw [hA]
    exact (E tip).analyticSource_tangent (.inr (some j))

set_option maxHeartbeats 1400000 in
theorem d8NativeStoppedCollar_local_normal_eventually_misses_assembled
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    {N : Set ℂ} (hN : N.Finite)
    (hParent : ∀ i j, i ≠ j →
      (d8StoppedContourSource E M i).closedSource ∩ (d8StoppedContourSource E M j).closedSource ⊆ N)
    (tip right : Bool) :
    let P := (E tip).collar (endpointLensUpper tip right)
    let k := d8NativeStoppedCollarIndex E M R tip right
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let Sasm := ⋃ i, (A i).closedSource
    let e : ℝ := if tip then -1 else 1
    ∀ᵐ s ∂volume.restrict (A k).support,
      s ∈ Ioo 0 P.len ∧
      P.point s ∈ Sasm \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        openedLipPhysicalNormal (P.point s) (P.velocity s) (e*τ) h ∉ Sasm := by
  intro P k RR A Sasm e
  obtain ⟨hSupport,hPoint,hTangent,hSign⟩ :=
    d8NativeStoppedCollar_parameter_receipt E M R circle kind tip right
  let σ := d8StoppedContourOrientation circle kind
  have hSasm : Sasm = ⋃ p, (d8StoppedContourSource E M p).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier RR
  have hSchedule := CauchyPhysicalNativeCells.physicalSources_directed_eventuallyOffContour RR σ
    (d8StoppedContourOrientation_sign circle kind hCircle) hN hParent k
  change (∀ᵐ s ∂volume.restrict (A k).support, (A k).point s ∈
      (⋃ p, (d8StoppedContourSource E M p).closedSource) \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        (A k).point s+((((σ k.1*τ)*h:ℝ):ℂ)*I)*(A k).tangent s ∉
          ⋃ p, (d8StoppedContourSource E M p).closedSource) at hSchedule
  rw [← hSasm] at hSchedule
  have hParam : ∀ᵐ s ∂volume.restrict (A k).support, s ∈ Ioo 0 P.len := by
    have hm : volume.restrict (Ioo (0:ℝ) P.len) = volume.restrict (A k).support := by
      rw [show (A k).support = Icc 0 P.len from hSupport]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc
    rw [← hm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hParam,hSchedule] with s hs ht
  have hs' : s ∈ Icc 0 P.len := Ioo_subset_Icc_self hs
  have hp : (A k).point s = P.point s := hPoint hs'
  have hv : (A k).tangent s = P.velocity s := hTangent hs'
  have he : σ k.1 = e := hSign
  refine ⟨hs,?_,?_⟩
  · simpa only [hp] using ht.1
  · intro τ hτ
    simpa only [openedLipPhysicalNormal,hp,hv,he] using ht.2 τ hτ

end Nuttall.DeficitI
