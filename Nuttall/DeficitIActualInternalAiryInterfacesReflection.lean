import Nuttall.DeficitIAnalyticConjReflection
import Nuttall.DeficitIPhysicalCanonicalInverseReflection
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitIActualAiryLensDirectionCube
import Nuttall.DeficitILensCommonCollar
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace Nuttall.DeficitI
open Complex Set Filter Metric
open scoped Topology ComplexConjugate
noncomputable section

/-- The exact germ of the two canonical inverse charts extends to
their whole common open model ball by the complex identity theorem.
No extra q-dependent shrink of the physical Airy radius is needed. -/
theorem physical_endpoint_inverse_height_reflection_on_common_model_ball
    {A B : ℂ} {F G : ℂ→ℂ} {r s r' s' dlo dhi K dlo' dhi' K' : ℝ}
    (U : PhysicalEndpointInverseCertificate A F r s dlo dhi K)
    (L : PhysicalEndpointInverseCertificate B G r' s' dlo' dhi' K')
    (hs : 0 < s) (hs' : 0 < s')
    (hGerm : ∀ᶠ z in 𝓝 (0:ℂ), L.Z (conj z)=conj (U.Z z)) :
    ∀ z∈ball (0:ℂ) (min s s'), L.Z (conj z)=conj (U.Z z) := by
  let V := ball (0:ℂ) (min s s')
  have hV : IsOpen V := isOpen_ball
  have h₀ : (0:ℂ)∈V := mem_ball_self (lt_min hs hs')
  have hU : AnalyticOnNhd ℂ U.Z V :=
    fun z hz => U.analytic z (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz))
  have hL : AnalyticOnNhd ℂ L.Z V :=
    fun z hz => L.analytic z (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz))
  have hReflect : AnalyticOnNhd ℂ (fun z => conj (U.Z (conj z))) V := by
    have h := analyticOnNhd_conj_reflected hV hU
    intro z hz
    apply h
    change conj z∈V
    simpa only [V,mem_ball,dist_zero_right,Complex.norm_conj] using hz
  have hConj0 : Tendsto (conj : ℂ→ℂ) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    simpa only [map_zero] using (Complex.continuous_conj.continuousAt.tendsto :
      Tendsto (conj : ℂ→ℂ) (𝓝 (0:ℂ)) (𝓝 (conj (0:ℂ))))
  have hEq : ∀ᶠ z in 𝓝 (0:ℂ), L.Z z = conj (U.Z (conj z)) := by
    filter_upwards [hConj0.eventually hGerm] with z hz
    simpa only [Complex.conj_conj] using hz
  have hEq' : ∀ᶠ z in 𝓝[≠] (0:ℂ), L.Z z = conj (U.Z (conj z)) :=
    hEq.filter_mono nhdsWithin_le_nhds
  have hAll := hL.eqOn_of_preconnected_of_frequently_eq hReflect
    (convex_ball (0:ℂ) _).isPreconnected h₀ hEq'.frequently
  intro z hz
  have hz' : conj z∈V := by
    simpa only [V,mem_ball,dist_zero_right,Complex.norm_conj] using hz
  simpa only [Complex.conj_conj] using hAll hz'

/-- Exact reflection of a clipped internal physical direction, with
the same parameter on the two inverse certificates and no replacement
of the physical disk by an angular condition. -/
theorem actual_internalAiry_unitAxis_conj_iff
    {A B : ℂ} {F G : ℂ→ℂ} {r s r' s' dlo dhi K dlo' dhi' K' C₁ ρ : ℝ}
    (U : PhysicalEndpointInverseCertificate A F r s dlo dhi K)
    (L : PhysicalEndpointInverseCertificate B G r' s' dlo' dhi' K')
    (hA : B=conj A) (hCut : C₁*ρ < min s s')
    (hMatch : ∀ z∈ball (0:ℂ) (min s s'), L.Z (conj z)=conj (U.Z z))
    (u : ℂ) (hu : ‖u‖=1) (w : ℂ) :
    w∈d8InternalAiryUnitAxis L (conj u) C₁ ρ ↔
      conj w∈d8InternalAiryUnitAxis U u C₁ ρ := by
  have hp (t : ℝ) (ht : t∈Icc 0 (C₁*ρ)) :
      L.Z (conj u*(t:ℂ))=conj (U.Z (u*(t:ℂ))) := by
    have hMem : u*(t:ℂ)∈ball (0:ℂ) (min s s') := by
      rw [mem_ball,dist_zero_right,Complex.norm_mul,hu,one_mul,Complex.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hCut
    simpa only [map_mul,Complex.conj_ofReal] using hMatch _ hMem
  have hB : w∈closedBall B ρ ↔ conj w∈closedBall A ρ := by
    rw [hA,mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
    have he : conj (w-conj A)=conj w-A := by
      rw [map_sub,Complex.conj_conj]
    rw [← he,Complex.norm_conj]
  constructor
  · rintro ⟨⟨t,ht,hL⟩,hw⟩
    refine ⟨⟨t,ht,?_⟩,hB.mp hw⟩
    change L.Z (conj u*(t:ℂ))=w at hL
    rw [hp t ht] at hL
    simpa only [Complex.conj_conj] using congrArg (conj : ℂ→ℂ) hL
  · rintro ⟨⟨t,ht,hU⟩,hw⟩
    refine ⟨⟨t,ht,?_⟩,hB.mpr hw⟩
    change U.Z (u*(t:ℂ))=conj w at hU
    change L.Z (conj u*(t:ℂ))=w
    rw [hp t ht,hU,Complex.conj_conj]

/-- The actual lower internal Airy bad set is exactly the reflection
of the upper one on the matched certificates. Positive/negative real
axes are fixed and the two actual oblique directions are interchanged. -/
theorem actual_internalAiry_sectorInterfaces_conj_iff
    {A B : ℂ} {F G : ℂ→ℂ} {r s r' s' dlo dhi K dlo' dhi' K' C₁ ρ : ℝ}
    (U : PhysicalEndpointInverseCertificate A F r s dlo dhi K)
    (L : PhysicalEndpointInverseCertificate B G r' s' dlo' dhi' K')
    (hA : B=conj A) (hCut : C₁*ρ < min s s')
    (hGerm : ∀ᶠ z in 𝓝 (0:ℂ), L.Z (conj z)=conj (U.Z z))
    (hs : 0 < s) (hs' : 0 < s') (w : ℂ) :
    w∈d8InternalAirySectorInterfaces L C₁ ρ ↔
      conj w∈d8InternalAirySectorInterfaces U C₁ ρ := by
  have hm := physical_endpoint_inverse_height_reflection_on_common_model_ball U L hs hs' hGerm
  have h1 := actual_internalAiry_unitAxis_conj_iff U L hA hCut hm 1 (by simp) w
  have h2 := actual_internalAiry_unitAxis_conj_iff U L hA hCut hm (-1) (by simp) w
  have h3 := actual_internalAiry_unitAxis_conj_iff U L hA hCut hm
    (cauchyAiryLensDirection true) (cauchyAiryLensDirection_unit true) w
  have h4 := actual_internalAiry_unitAxis_conj_iff U L hA hCut hm
    (cauchyAiryLensDirection false) (cauchyAiryLensDirection_unit false) w
  simp only [map_one,map_neg] at h1 h2
  simp only [actual_airy_lens_direction_conj,Bool.not_true] at h3
  simp only [actual_airy_lens_direction_conj,Bool.not_false] at h4
  simp only [d8InternalAirySectorInterfaces,d8InternalAiryRealAxes,
    d8InternalAiryOblique_eq_unitAxis,Set.mem_union,h1,h2,h3,h4]
  tauto

/-- The actual forward charts inherit the proved whole-model inverse
reflection on the admitted physical lower disk. Only the upper
point's existing admission guards are needed. -/
theorem actual_forward_chart_conj_of_common_model_inverse
    {Q : LensCommonCollar.Scales} {A B w : ℂ}
    {F F₁ F₂ G G₁ G₂ Z Z₁ W W₁ : ℂ→ℂ} {σ τ : ℝ}
    (CU : LensCommonCollar.Chart Q A F F₁ F₂ Z Z₁ σ)
    (CL : LensCommonCollar.Chart Q B G G₁ G₂ W W₁ τ)
    (hInv : ∀ z∈ball (0:ℂ) Q.S, W (conj z)=conj (Z z))
    (hU : conj w∈closedBall A Q.R) (hM : F (conj w)∈ball (0:ℂ) Q.S) :
    G w=conj (F (conj w)) := by
  have hZU := CU.left _ hU (ball_subset_closedBall hM)
  have hBack : W (conj (F (conj w)))=w := by rw [hInv _ hM,hZU,Complex.conj_conj]
  have hL : conj (F (conj w))∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj] using ball_subset_closedBall hM
  have he := CL.right _ hL
  exact (congrArg G hBack).symm.trans he

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_inverse_height_reflection_on_common_model_ball
#print axioms Nuttall.DeficitI.actual_internalAiry_unitAxis_conj_iff
#print axioms Nuttall.DeficitI.actual_internalAiry_sectorInterfaces_conj_iff

#print axioms Nuttall.DeficitI.actual_forward_chart_conj_of_common_model_inverse
