import Nuttall.DeficitICauchyNativeRegularAnalyticSource
import Nuttall.DeficitICauchyLensPhysicalSubdivision
import Nuttall.DeficitICauchyNativeRadialIncidences

/-! Genuine native short sources for the actual angular turn and
parallel arm. Each local normal and each cell contact uses the same
translated arclength coordinates as its physical operator. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI

/-- Exact unpadded local chart for one genuinely translated source
cell. Parent coordinates, its literal tangent, and the existing
verified short-arc input remain attached to the source. -/
structure CauchyNativeParentArcCell (A : CauchyAnalyticSource) (γ v : ℝ → ℂ)
    (parentLength offset κ length : ℝ) where
  support : A.support = Icc 0 length
  point : EqOn A.point (fun s => γ (offset+s)) A.support
  tangent : EqOn A.tangent (fun s => v (offset+s)) A.support
  parentParameter_mem : ∀ s ∈ A.support, offset+s ∈ Icc 0 parentLength
  shortData : CauchyArcData (fun s => γ (offset+s)) (fun s => v (offset+s)) κ length

structure D8NativeShortSubdivision (γ v : ℝ → ℂ) (κ L : ℝ) where
  source : Fin (cauchyArcSubdivision_count κ L) → CauchyAnalyticSource
  support : ∀ i, (source i).support = Icc 0 (cauchyArcSubdivision_length κ L)
  point : ∀ i, EqOn (source i).point
    (fun s => γ (cauchyArcSubdivision_start κ L i+s)) (source i).support
  tangent : ∀ i, EqOn (source i).tangent
    (fun s => v (cauchyArcSubdivision_start κ L i+s)) (source i).support
  closedSource : ∀ i, (source i).closedSource = γ '' cauchyArcSubdivision_closed κ L i
  carrier : (⋃ i, (source i).closedSource) = γ '' Icc 0 L
  injective : ∀ i, InjOn (source i).point (source i).support
  ownNormalMiss : ∀ i s, s ∈ (source i).support →
    ∀ h : ℝ, h ≠ 0 → (source i).point s+(h : ℂ)*I*(source i).tangent s ∉ (source i).closedSource
  finiteContacts : ∀ i j, i ≠ j → ((source i).closedSource ∩ (source j).closedSource).Finite
  parentParameter_mem : ∀ i s, s ∈ (source i).support →
    cauchyArcSubdivision_start κ L i+s ∈ Icc 0 L
  shortData : ∀ i, CauchyArcData
    (fun s => γ (cauchyArcSubdivision_start κ L i+s))
    (fun s => v (cauchyArcSubdivision_start κ L i+s)) κ (cauchyArcSubdivision_length κ L)

def D8NativeShortSubdivision.cellChart {γ v : ℝ → ℂ} {κ L : ℝ}
    (T : D8NativeShortSubdivision γ v κ L) (i : Fin (cauchyArcSubdivision_count κ L)) :
    CauchyNativeParentArcCell (T.source i) γ v L
      (cauchyArcSubdivision_start κ L i) κ (cauchyArcSubdivision_length κ L) :=
  ⟨T.support i,T.point i,T.tangent i,T.parentParameter_mem i,T.shortData i⟩

/-- Translate existing exact short-arc cells to their native source
records. The curvature and normal argument are not reconstructed. -/
def d8NativeShortSubdivision_of_existing
    {γ v : ℝ → ℂ} {κ L : ℝ} (hL : 0 ≤ L) (hγ : InjOn γ (Icc 0 L))
    (H : ∀ i : Fin (cauchyArcSubdivision_count κ L),
      CauchyArcData (fun s => γ (cauchyArcSubdivision_start κ L i+s))
        (fun s => v (cauchyArcSubdivision_start κ L i+s)) κ
        (cauchyArcSubdivision_length κ L)) :
    D8NativeShortSubdivision γ v κ L := by
  let start := cauchyArcSubdivision_start κ L
  let len := cauchyArcSubdivision_length κ L
  let P : Fin (cauchyArcSubdivision_count κ L) → CauchyAnalyticSource :=
    fun i => endpointFiniteSource (H i).toFiniteArcData
  have hCoord (i : Fin (cauchyArcSubdivision_count κ L)) (s : ℝ) (hs : s ∈ Icc 0 len) :
      start i+s ∈ cauchyArcSubdivision_closed κ L i := by
    apply (cauchyArcSubdivision_mem_closed_iff κ L i (start i+s)).mpr
    simpa only [start,add_sub_cancel_left] using hs
  have hPt (i : Fin (cauchyArcSubdivision_count κ L)) :
      EqOn (P i).point (fun s => γ (start i+s)) (P i).support := by
    intro s hs
    change (Icc (0:ℝ) len).indicator (fun t => γ (start i+t)) s = γ (start i+s)
    have hs' : s ∈ Icc 0 len := hs
    exact indicator_of_mem hs' _
  have hV (i : Fin (cauchyArcSubdivision_count κ L)) :
      EqOn (P i).tangent (fun s => v (start i+s)) (P i).support := by
    intro s hs
    change (Icc (0:ℝ) len).indicator (fun t => v (start i+t)) s = v (start i+s)
    have hs' : s ∈ Icc 0 len := hs
    exact indicator_of_mem hs' _
  have hClosed (i : Fin (cauchyArcSubdivision_count κ L)) :
      (P i).closedSource = γ '' cauchyArcSubdivision_closed κ L i := by
    have hC : IsClosed ((fun s => γ (start i+s)) '' Icc 0 len) :=
      (isCompact_Icc.image_of_continuousOn (H i).toFiniteArcData.continuousOn).isClosed
    unfold CauchyAnalyticSource.closedSource
    rw [Set.image_congr (hPt i)]
    change closure ((fun s => γ (start i+s)) '' Icc 0 len) = _
    rw [hC.closure_eq]
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨start i+s,hCoord i s hs,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      have hs := (cauchyArcSubdivision_mem_closed_iff κ L i t).mp ht
      have he : start i+(t-start i)=t := by ring
      exact ⟨t-start i,hs,congrArg γ he⟩
  refine ⟨P,fun _ => rfl,hPt,hV,hClosed,?_,?_,?_,?_,?_,H⟩
  · simp_rw [hClosed]
    rw [← Set.image_iUnion,cauchyArcSubdivision_closed_union κ hL]
  · intro i s hs t ht he
    have hst : γ (start i+s) = γ (start i+t) := (hPt i hs).symm.trans (he.trans (hPt i ht))
    have Hst := hγ (cauchyArcSubdivision_closed_subset κ hL i (hCoord i s hs))
      (cauchyArcSubdivision_closed_subset κ hL i (hCoord i t ht)) hst
    exact add_left_cancel Hst
  · exact fun i s hs h hh =>
      (P i).normal_shortArc_miss (H i) Subset.rfl (hPt i) (hV i) hs hh
  · intro i j hij
    rw [hClosed i,hClosed j,← hγ.image_inter
      (cauchyArcSubdivision_closed_subset κ hL i) (cauchyArcSubdivision_closed_subset κ hL j)]
    have hNe : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hNe with h|h
    · apply (finite_singleton (γ (cauchyArcSubdivision_end κ L i))).subset
      rintro _ ⟨t,ht,rfl⟩
      rw [(cauchyArcSubdivision_closed_overlap κ hL h ht.1 ht.2).1]
      exact mem_singleton _
    · apply (finite_singleton (γ (cauchyArcSubdivision_end κ L j))).subset
      rintro _ ⟨t,ht,rfl⟩
      rw [(cauchyArcSubdivision_closed_overlap κ hL h ht.2 ht.1).1]
      exact mem_singleton _

  · intro i s hs
    exact cauchyArcSubdivision_closed_subset κ hL i (hCoord i s hs)

/-- Actual short-cell sources for the angular-turn parent, with its
previously verified fixed count and literal arclength carrier. -/
theorem PhysicalEndpointInverseCertificate.nativeTurn_shortSources
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S) :
    let d := C₁*ρ
    let ψ := fun t => D.Z (lensTransition ρ c₁ C₁ bank t)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let L := cauchyCurveArclength w d (2*d)
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let γ := cauchyCurveArclengthParam ψ w d (d/2) S
    let v := cauchyCurveArclengthTangent w d (d/2) S
    (cauchyArcSubdivision_count κ L : ℝ) ≤
      d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi K S+1 ∧
      Nonempty (D8NativeShortSubdivision γ v κ L) := by
  intro d ψ w L κ γ v
  have hd : 0 ≤ d := mul_nonneg hC.le hρ.le
  have RT := D.regular_lensTurn bank hρ hc hC hSmall hdlo hdhi hCap
  have hLT : 0 ≤ L := RT.arclengthParam.toFiniteArcData.length_nonneg
  have hψ : InjOn ψ (Icc d (2*d)) :=
    D.lensTransition_injOn (ρ := ρ) (c₁ := c₁) (C₁ := C₁) (start := d) (stop := 2*d) bank hd hCap.le
  have hγ : InjOn γ (Icc 0 L) := by
    intro s hs t ht he
    exact RT.inverse_strictMonoOn.injOn hs ht (hψ (RT.inverse_mem hs) (RT.inverse_mem ht) he)
  have H := D.lensTurn_shortSubdivision bank hρ hc hC hSmall hdlo hdhi hCap
  exact ⟨H.1,⟨d8NativeShortSubdivision_of_existing (γ := γ) (v := v) (κ := κ) (L := L) hLT hγ H.2⟩⟩

/-- Actual short-cell sources for the chosen clipped parallel parent,
with the existing O(1/ρ) count and real upper radial stop. -/
theorem PhysicalEndpointInverseCertificate.nativeParallel_shortSources
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S) :
    let d := C₁*ρ
    let ψ := fun t => D.Z (lensTransition ρ c₁ C₁ bank t)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let L := cauchyCurveArclength w (2*d) stop
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let γ := cauchyCurveArclengthParam ψ w (2*d) (d/2) S
    let v := cauchyCurveArclengthTangent w (2*d) (d/2) S
    (cauchyArcSubdivision_count κ L : ℝ) ≤
      (S/2+(d8LensTurnSpeedCap dlo*S)*d8LensSubdivisionRadiusWeight dlo dhi K S)/d ∧
      Nonempty (D8NativeShortSubdivision γ v κ L) := by
  intro d ψ w L κ γ v
  have hd : 0 ≤ 2*d := by dsimp only [d]; positivity
  have RP := D.regular_lensParallel bank hρ hc hC hSmall hdlo hdhi hStop hS
  have hLP : 0 ≤ L := RP.arclengthParam.toFiniteArcData.length_nonneg
  have hψ : InjOn ψ (Icc (2*d) stop) :=
    D.lensTransition_injOn (ρ := ρ) (c₁ := c₁) (C₁ := C₁) (start := 2*d) (stop := stop) bank hd hS.le
  have hγ : InjOn γ (Icc 0 L) := by
    intro s hs t ht he
    exact RP.inverse_strictMonoOn.injOn hs ht (hψ (RP.inverse_mem hs) (RP.inverse_mem ht) he)
  have H := D.lensParallel_shortSubdivision bank hρ hc hC hSmall hdlo hdhi hStop hS
  exact ⟨H.1,⟨d8NativeShortSubdivision_of_existing (γ := γ) (v := v) (κ := κ) (L := L) hLP hγ H.2⟩⟩

end Nuttall.DeficitI
