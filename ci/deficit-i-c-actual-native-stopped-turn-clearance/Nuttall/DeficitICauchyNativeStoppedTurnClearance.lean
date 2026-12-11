import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualNativeDirectedRefinement
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitINativeTurnPhysicalChartData
import Nuttall.DeficitIOpenedLipGraphNormalSides

/-! An exact selected native turn cell uses C's actual whole turning
frame after translation by its recorded arclength offset. No change
is made to the turn's nonconstant angular chart. Apply the existing
directed physical schedule on the whole assembled contour. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem d8NativeStoppedTurn_local_normal_eventually_misses_assembled
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ p, (M bank p).closedSource))
    {N : Set ℂ} (hN : N.Finite)
    (hParent : ∀ i j, i ≠ j →
      (d8StoppedContourSource E M i).closedSource ∩ (d8StoppedContourSource E M j).closedSource ⊆ N)
    {A₀ : ℂ} {F : ℂ → ℂ} {R₀ S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R₀ S dlo dhi K)
    (tip right : Bool)
    (hRadial : (R right (.inl (tip,false))).StoppedRadialLiteral D
      (endpointLensUpper tip right) false ρ c₁ C₁ stop)
    (i : Fin (R right (.inl (tip,false))).cells.count) :
    let T := D.nativeTurnFrame ρ c₁ C₁ tip right
    let W := R right (.inl (tip,false))
    let k : D8StoppedArcIndex E M R := ⟨.inr (right,.inl (tip,false)),i⟩
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let Sasm := ⋃ k, (A k).closedSource
    let u (s : ℝ) := W.start i+s
    let e : ℝ := if tip then -1 else 1
    ∀ᵐ s ∂volume.restrict (A k).support,
      u s ∈ Ioo 0 T.len ∧
      (A k).point s = T.point (u s) ∧ (A k).tangent s = T.tangent (u s) ∧
      T.point (u s) ∈ Sasm \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        openedLipPhysicalNormal (T.point (u s)) (T.tangent (u s)) (e*τ) h ∉ Sasm := by
  intro T W k RR A Sasm u e
  let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
  have hLit : W.LiteralParent T.point T.tangent κ T.len := hRadial
  have hCell : CauchyNativeParentArcCell (A k) T.point T.tangent T.len
      (W.start i) κ W.length := hLit.cell i
  let kind := fun _ : Bool => d8StoppedLipParent_direction
  let ε := d8StoppedContourOrientation circle kind
  have he : ε k.1 = e := rfl
  let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
  have hEq : Sasm = carrier :=
    (CauchyPhysicalNativeCells.physicalSources_carrier RR).trans
      (d8StoppedContour_closedSources_eq E M Lip hLip)
  have hSchedule : ∀ᵐ s ∂volume.restrict (A k).support,
      (A k).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR N ∧
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
        openedLipPhysicalNormal ((A k).point s) ((A k).tangent s) (ε k.1*τ) h ∉ carrier :=
    d8StoppedContour_nativeRefined_directed_traceSchedule E M Lip circle kind hCircle
      hLip (fun b j => (R b j).cells) N hN hParent k
  have hOpen : ∀ᵐ s ∂volume.restrict (A k).support, s ∈ Ioo 0 W.length := by
    have hm : volume.restrict (Ioo (0:ℝ) W.length) = volume.restrict (A k).support := by
      rw [hCell.support]
      exact Measure.restrict_congr_set Ioo_ae_eq_Icc
    rw [← hm]
    exact ae_restrict_mem measurableSet_Ioo
  have hBounds := hCell.boundedParameterInterval
  filter_upwards [hOpen,hSchedule] with s hs hS
  have hs' : s ∈ (A k).support := hCell.support.symm ▸ Ioo_subset_Icc_self hs
  have hu : u s ∈ Ioo 0 T.len :=
    ⟨add_pos_of_nonneg_of_pos hBounds.1 hs.1,by
      change W.start i+s < T.len
      linarith only [hBounds.2,hs.2]⟩
  have hp : (A k).point s = T.point (u s) := hCell.point hs'
  have hv : (A k).tangent s = T.tangent (u s) := hCell.tangent hs'
  refine ⟨hu,hp,hv,?_,?_⟩
  · simpa only [hp,hEq] using hS.1
  · intro τ hτ
    simpa only [hp,hv,he,hEq] using hS.2 τ hτ

end Nuttall.DeficitI
