import Nuttall.DeficitICauchyNativeRegularAnalyticSource
import Nuttall.DeficitICauchyNativeTurnParallelCarrier
import Nuttall.DeficitICauchyNativeRadialIncidences
import Nuttall.DeficitICauchyLensEndpointCarrier

/-! Two native continuation sources on an actual endpoint lip, with
the existing physical collar from that same D27 frame. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

/-- For one bank at one actual endpoint, register the turn and
parallel arm as native sources. Their union with the pre-existing
native collar is exactly the actual clipped C model support. -/
theorem PhysicalEndpointInverseCertificate.nativeEndpointLipSources
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (E : CauchyLensEndpointAssemblyData) (hZ : E.chart.Z = D.Z) (bank : Bool)
    (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hCollarStop : (E.collar bank).stop = C₁*E.ρ)
    (hEnd : 2*(C₁*E.ρ) < stop) (hS : stop < S) :
    let d := C₁*E.ρ
    let start := (E.collar bank).start
    ∃ M : Bool → CauchyAnalyticSource,
      (M false).closedSource = D.Z '' (lensTransition E.ρ c₁ C₁ bank '' Icc d (2*d)) ∧
      (M true).closedSource = D.Z '' (lensHorizontal (c₁*E.ρ) bank '' Icc (2*d) stop) ∧
      (∀ j, InjOn (M j).point (M j).support) ∧
      ((E.analyticSource (.inr (some bank))).closedSource ∪ ⋃ j, (M j).closedSource) =
        D.Z '' modelSupport E.ρ c₁ C₁ start stop bank := by
  intro d start
  have hD : 0 < d := mul_pos hC E.ρ_pos
  have h2S : 2*d < S := hEnd.trans hS
  have RT := D.regular_lensTurn bank E.ρ_pos hc hC hSmall hdlo hdhi h2S
  have RP := D.regular_lensParallel bank E.ρ_pos hc hC hSmall hdlo hdhi hEnd.le hS
  have H := D.turnParallel_native_carriers bank E.ρ_pos hc hC hSmall hdlo hdhi hEnd hS
  let MT := RT.nativeAnalyticSource
  let MP := RP.nativeAnalyticSource
  let M : Bool → CauchyAnalyticSource
    | false => MT
    | true => MP
  have hMT : (M false).closedSource = D.Z '' (lensTransition E.ρ c₁ C₁ bank '' Icc d (2*d)) :=
    RT.nativeAnalyticSource_closedSource.trans (RT.arclengthParam_image.symm.trans H.2.1)
  have hMP : (M true).closedSource = D.Z '' (lensHorizontal (c₁*E.ρ) bank '' Icc (2*d) stop) :=
    RP.nativeAnalyticSource_closedSource.trans (RP.arclengthParam_image.symm.trans H.2.2.1)
  have hStart0 : 0 ≤ start := (E.collar bank).start_pos.le
  have hStart : start ≤ d := by
    have H₀ := (E.collar bank).regular.ordered
    rw [hCollarStop] at H₀
    exact H₀
  have hInj := D.lensTransition_injOn (ρ := E.ρ) (c₁ := c₁) (C₁ := C₁) bank hStart0 hS.le
  have hD₂ : d ≤ 2*d := by linarith only [hD]
  have hTI : Icc d (2*d) ⊆ Icc start stop :=
    fun _ ht => ⟨hStart.trans ht.1,ht.2.trans hEnd.le⟩
  have hPI : Icc (2*d) stop ⊆ Icc start stop :=
    fun _ ht => ⟨(hStart.trans hD₂).trans ht.1,ht.2⟩
  have hF : (E.analyticSource (.inr (some bank))).closedSource =
      D.Z '' (lensRay bank '' Icc start d) := by
    rw [E.collar_closedSource bank,hCollarStop,← Set.image_comp D.Z (lensRay bank) (Icc start d)]
    apply Set.image_congr
    intro t ht
    change E.chart.Z (cauchyAiryLensDirection bank*(t : ℂ)) = D.Z (lensRay bank t)
    rw [hZ,d8AiryModelRay_eq]
  have hUnion : (⋃ j, (M j).closedSource) =
      (D.Z '' (lensTransition E.ρ c₁ C₁ bank '' Icc d (2*d))) ∪
        (D.Z '' (lensHorizontal (c₁*E.ρ) bank '' Icc (2*d) stop)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      cases j
      · rw [hMT] at hj
        exact Or.inl hj
      · rw [hMP] at hj
        exact Or.inr hj
    · rintro (hz|hz)
      · refine mem_iUnion_of_mem false ?_
        rwa [hMT]
      · refine mem_iUnion_of_mem true ?_
        rwa [hMP]
  refine ⟨M,hMT,hMP,?_,?_⟩
  · intro j
    cases j
    · exact RT.nativeAnalyticSource_injOn (hInj.mono hTI)
    · exact RP.nativeAnalyticSource_injOn (hInj.mono hPI)
  · simp only [hF,hUnion,modelSupport,Set.image_union,union_assoc,d]

end Nuttall.DeficitI
