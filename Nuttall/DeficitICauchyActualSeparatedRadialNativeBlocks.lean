import Nuttall.DeficitICauchyNativeCellSeparatedBlock
import Nuttall.DeficitICauchyScaledSubdivisionBlocks
import Nuttall.DeficitICauchyLensOppositeTransition
import Nuttall.DeficitICauchyLensAddedOppositeTips

/-! Quantitative separated pairs among actual continuation cells.
Each literal source chart supplies the original integration measure;
opposite model banks and opposite physical endpoints are different
geometric cases and use their different verified gap estimates. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

theorem CauchyNativeParentArcCell.separatedBlocks_scale
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ}
    {L M a b κ κ' ℓ m ρ K c : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (H : CauchyNativeParentArcCell B μ w M b κ' m)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hc : 0 < c) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ K*ρ)
    (hGap : ∀ z ∈ A.closedSource, ∀ u ∈ B.closedSource, c*ρ ≤ ‖z-u‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi*c) ∧ ‖U‖ ≤ K/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  have hSep (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 m) :
      c*ρ ≤ ‖γ (a+s)-μ (b+t)‖ := by
    have hsA : s ∈ A.support := J.support.symm ▸ hs
    have htB : t ∈ B.support := H.support.symm ▸ ht
    exact hGap _ (subset_closure ⟨s,hsA,J.point hsA⟩)
      _ (subset_closure ⟨t,htB,H.point htB⟩)
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchyEndpointSeparatedArcs_both_scale
    J.shortData.toFiniteArcData H.shortData.toFiniteArcData hσ hτ hρ hK hc hℓ hm hSep
  rw [← J.support,← H.support] at hTR hUR
  exact ⟨T,U,hT,hU,
    hTR.congrOn B.support_measurable (fun _ hs => (J.point hs).symm)
      (fun _ ht => (H.point ht).symm) (fun _ ht => (H.tangent ht).symm),
    hUR.congrOn A.support_measurable (fun _ ht => (H.point ht).symm)
      (fun _ hs => (J.point hs).symm) (fun _ hs => (J.tangent hs).symm)⟩

set_option maxHeartbeats 800000 in
theorem d8ActualOppositeRadialBanks_nativeCells_blocks
    {q : Scales} {O : ℂ} {F : ℂ → ℂ} {dlo dhi ρ K : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (hρ : 0 < ρ) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ}
    {L M a b κ κ' ℓ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (H : CauchyNativeParentArcCell B μ w M b κ' m)
    (hA : A.closedSource ⊆ (D.Z ∘ lensTransition ρ q.c₁ q.C₁ true) '' Icc (q.C₁*ρ) q.S)
    (hB : B.closedSource ⊆ (D.Z ∘ lensTransition ρ q.c₁ q.C₁ false) '' Icc (q.C₁*ρ) q.S)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hK : 0 ≤ K) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ K*ρ) :
    let c := (2*q.c₁)/((10/9 : ℝ)*dhi)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi*c) ∧ ‖U‖ ≤ K/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  intro c
  have hc : 0 < c := div_pos (mul_pos (by norm_num) q.c₁_pos) (mul_pos (by norm_num) hdhi)
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  apply J.separatedBlocks_scale H hσ hτ hρ hK hc hℓ hm
  intro z hz u hu
  obtain ⟨r,hr,hrz⟩ := hA hz
  obtain ⟨t,ht,htu⟩ := hB hu
  have hrz' : D.Z (lensTransition ρ q.c₁ q.C₁ true r) = z := hrz
  have htu' : D.Z (lensTransition ρ q.c₁ q.C₁ false t) = u := htu
  rw [← hrz',← htu']
  have he : c*ρ = 2*(q.c₁*ρ)/((10/9 : ℝ)*dhi) := by dsimp only [c]; ring
  rw [he]
  exact D.lensTransition_opposite_distance hρ q.c₁_pos hC hSmall hdhi hr ht

set_option maxHeartbeats 800000 in
theorem d8ActualOppositeTips_radialNativeCells_blocks
    {q : Scales} {A₀ B₀ : ℂ} {F F₁ F₂ Z Z₁ G G₁ G₂ W W₁ : ℂ → ℂ}
    {b ρ K : ℝ}
    (CU : Chart q A₀ F F₁ F₂ Z Z₁ 1) (CL : Chart q B₀ G G₁ G₂ W W₁ (-1))
    (hUA : A₀.im = b) (hLB : B₀.im = -b) (hDepth : q.V*q.S ≤ b)
    (hρ : 0 < ρ) (hSep : ρ ≤ 2*q.V*(q.S-q.upper)) (bankU bankL : Bool)
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ}
    {L M a a' κ κ' ℓ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (H : CauchyNativeParentArcCell B μ w M a' κ' m)
    (hA : A.closedSource ⊆ (Z ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper true bankU)) ''
      Icc (q.C₁*ρ) q.upper)
    (hB : B.closedSource ⊆ (W ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper false bankL)) ''
      Icc (q.C₁*ρ) q.upper)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hK : 0 ≤ K) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ K*ρ) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi) ∧ ‖U‖ ≤ K/(2*Real.pi) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  have hGap : ∀ z ∈ A.closedSource, ∀ u ∈ B.closedSource, 1*ρ ≤ ‖z-u‖ := by
    intro z hz u hu
    obtain ⟨r,hr,hrz⟩ := hA hz
    obtain ⟨t,ht,htu⟩ := hB hu
    have hrz' : Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper true bankU) r) = z := hrz
    have htu' : W (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper false bankL) t) = u := htu
    rw [one_mul,← hrz',← htu']
    exact hSep.trans (d8AddedOppositeTips_height_gap CU CL hUA hLB hDepth hρ.le bankU bankL hr ht).2
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ :=
    J.separatedBlocks_scale H hσ hτ hρ hK (by norm_num : (0:ℝ) < 1) hℓ hm hGap
  exact ⟨T,U,by simpa only [mul_one] using hT,by simpa only [mul_one] using hU,hTR,hUR⟩

end Nuttall.DeficitI
