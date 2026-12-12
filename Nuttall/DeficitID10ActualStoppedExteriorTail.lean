import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICurvedGraphComplement
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Connected

/-! The actual stopped contour admits a positive real exterior
tail, even when the original cut and the two closed endpoint
disks are included as barriers. This is a geometric receipt for
a global H selector, not a definition of H. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedGraphComplement
open scoped Topology

set_option autoImplicit false

/-- Closed native finite cells are compact by their actual source
parameter, not by measurability or finite measure alone. -/
theorem CauchyNativeParentArcCell.closedSource_isCompact
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L o κ ℓ : ℝ}
    (D : CauchyNativeParentArcCell A γ v L o κ ℓ) : IsCompact A.closedSource := by
  let W := fun s : ℝ => γ (o+s)
  have hW : ContinuousOn W (Icc 0 ℓ) :=
    fun s hs => (D.shortData.curveDeriv s hs).continuousAt.continuousWithinAt
  have hC : IsCompact (W '' Icc 0 ℓ) := isCompact_Icc.image_of_continuousOn hW
  have hP : A.point '' A.support = W '' Icc 0 ℓ := by
    calc
      _ = W '' A.support := Set.image_congr D.point
      _ = _ := by rw [D.support]
  rw [CauchyAnalyticSource.closedSource, hP, hC.isClosed.closure_eq]
  exact hC

theorem CauchyPhysicalNativeArcRefinement.closedSource_isCompact
    {A : CauchyAnalyticSource} (D : CauchyPhysicalNativeArcRefinement A) :
    IsCompact A.closedSource := by
  rw [← D.cells.carrier]
  exact isCompact_iUnion (fun i => (D.chart i).closedSource_isCompact)

private theorem d8StoppedCollar_isCompact
    (E : Bool → CauchyLensEndpointAssemblyData) (tip bank : Bool) :
    IsCompact (d8StoppedCollarCarrier E tip bank) := by
  let j := Bool.xor tip bank
  change IsCompact ((E tip).chart.point j '' Icc ((E tip).collar j).start ((E tip).collar j).stop)
  rw [← (E tip).collar_closedSource j, (E tip).analyticSource_closedSource]
  change IsCompact (closure (((E tip).collar j).point '' Icc 0 ((E tip).collar j).len))
  have hC := isCompact_Icc.image_of_continuousOn ((E tip).collar j).finiteData.continuousOn
  rw [hC.isClosed.closure_eq]
  exact hC

/-- Compactness of the literal clipped lips from the same continuation
parents and native arc charts that are used in the D9 operator. -/
theorem d8StoppedLip_actualRefinement_isCompact
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource)) (bank : Bool) : IsCompact (Lip bank) := by
  rw [hLip bank]
  exact ((d8StoppedCollar_isCompact E false bank).union
    (d8StoppedCollar_isCompact E true bank)).union
      (isCompact_iUnion (fun i => (R bank i).closedSource_isCompact))

set_option maxHeartbeats 1100000 in
/-- The positive real ray has a cofinal tail in the unbounded
right-hand complementary component of the exact native carrier,
also avoiding the closed disks and the original curved cut.
The global H on this component is not prescribed by this theorem. -/
theorem d8ActualStoppedContour_positive_real_exterior_tail
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    {b : ℝ} {χ : ℝ → ℝ} (hχ : ContinuousOn χ (Icc (-b) b))
    {Sasm : Set ℂ}
    (hSasm : Sasm = (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) :
    let B := Sasm ∪ ((⋃ i, closedBall (E i).chart.tip (E i).ρ) ∪ curvedCut b χ)
    ∃ X₀ : ℝ, 0 < X₀ ∧
      (∀ x ∈ Ici X₀, (x : ℂ) ∉ B ∧ (x : ℂ) ∈ connectedComponentIn Bᶜ (X₀ : ℂ)) ∧
      ¬ Bornology.IsBounded (connectedComponentIn Bᶜ (X₀ : ℂ)) := by
  intro B
  let D := ⋃ i, closedBall (E i).chart.tip (E i).ρ
  let K := curvedCut b χ
  let C := D ∪ ((⋃ j, Lip j) ∪ K)
  have hK : IsCompact K := by
    change IsCompact (curvedCut b χ)
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hχ
  have hD : IsCompact D := isCompact_iUnion (fun tip : Bool =>
      isCompact_closedBall ((E tip).chart.tip) ((E tip).ρ))
  have hL : IsCompact (⋃ bank, Lip bank) :=
    isCompact_iUnion (d8StoppedLip_actualRefinement_isCompact E M R Lip hLip)
  have hC : IsCompact C := hD.union (hL.union hK)
  obtain ⟨T, hT⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded
  let hi := max (E false).chart.tip.re (E true).chart.tip.re
  let X₀ := max (max T hi) 0+1
  have hX : 0 < X₀ := by
    dsimp only [X₀]
    have hm : 0 ≤ max (max T hi) 0 := le_max_right _ _
    linarith only [hm]
  have hXT : T < X₀ := by
    dsimp only [X₀]
    have hm : T ≤ max (max T hi) 0 := (le_max_left _ _).trans (le_max_left _ _)
    linarith only [hm]
  have hXE : ∀ tip : Bool, (E tip).chart.tip.re < X₀ := by
    intro tip
    have he : (E tip).chart.tip.re ≤ hi := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hm := he.trans ((le_max_right T hi).trans (le_max_left (max T hi) 0))
    dsimp only [X₀]
    linarith only [hm]
  have hRay (tip : Bool) (s : ℝ) : ((E tip).outRay s).re = (E tip).chart.tip.re := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hOut tip]
    cases tip <;> simp [Complex.add_re, Complex.mul_re]
  have hTail (x : ℝ) (hx : x ∈ Ici X₀) : (x : ℂ) ∉ B := by
    have hNC : (x : ℂ) ∉ C := by
      intro h
      have hn := (le_abs_self ((x : ℂ)).re).trans ((Complex.abs_re_le_norm (x : ℂ)).trans (hT _ h))
      rw [Complex.ofReal_re] at hn
      exact (not_le_of_gt (hXT.trans_le hx)) hn
    intro h
    change (x : ℂ) ∈ Sasm ∪ (D ∪ K) at h
    rw [hSasm] at h
    rcases h with (hE | hLips) | (hDisks | hCut)
    · obtain ⟨tip, htip⟩ := mem_iUnion.mp hE
      rcases htip with hCircle | hRay'
      · change ‖(x : ℂ)-(E tip).chart.tip‖ = (E tip).ρ at hCircle
        have hd : (x : ℂ) ∈ closedBall (E tip).chart.tip (E tip).ρ := by
          exact mem_closedBall.mpr (by simpa only [dist_eq_norm, hCircle] using le_rfl (a := (E tip).ρ))
        exact hNC (Or.inl (mem_iUnion_of_mem tip hd))
      · obtain ⟨s, _, hs⟩ := hRay'
        have he : x = (E tip).chart.tip.re := by
          simpa only [hRay, Complex.ofReal_re] using (congrArg Complex.re hs).symm
        exact (ne_of_gt ((hXE tip).trans_le hx)) he
    · exact hNC (Or.inr (Or.inl hLips))
    · exact hNC (Or.inl hDisks)
    · exact hNC (Or.inr (Or.inr hCut))
  let P : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ici X₀
  have hP : P ⊆ Bᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hTail x hx
  have hPC : IsPreconnected P := isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have hPU : ¬ Bornology.IsBounded P := by
    intro h
    obtain ⟨A, hA⟩ := isBounded_iff_forall_norm_le.mp h
    let x := max X₀ (A+1)
    have hx : x ∈ Ici X₀ := mem_Ici.mpr (le_max_left X₀ (A+1))
    have hA' : A+1 ≤ x := le_max_right _ _
    have hz : (x : ℂ) ∈ P := mem_image_of_mem _ hx
    have hn := (le_abs_self ((x : ℂ)).re).trans ((Complex.abs_re_le_norm (x : ℂ)).trans (hA _ hz))
    rw [Complex.ofReal_re] at hn
    linarith only [hn, hA']
  have hBase : (X₀ : ℂ) ∈ P := mem_image_of_mem _ (mem_Ici.mpr (le_refl X₀))
  have hSame : P ⊆ connectedComponentIn Bᶜ (X₀ : ℂ) := hPC.subset_connectedComponentIn hBase hP
  refine ⟨X₀, hX, (fun x hx => ⟨hTail x hx, hSame (mem_image_of_mem _ hx)⟩), ?_⟩
  intro hb
  exact hPU (hb.subset hSame)

end Nuttall.DeficitI
