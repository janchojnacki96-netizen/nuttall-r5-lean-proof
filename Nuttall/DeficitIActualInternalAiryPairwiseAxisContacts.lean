import Nuttall.DeficitIActualInternalAiryCriticalEndpointHeights
import Nuttall.DeficitIActualInsideCutExactNegativeAxis

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot LensEndpointAngles LensEndpointActualExit
noncomputable section

/-- Two different actual clipped unit-ray interfaces of the same
inverse chart have exactly the tip as common point. This uses
certified inverse uniqueness for the whole selected model range,
not a small Taylor approximation. -/
theorem actual_internalAiry_distinct_unit_axes_inter_eq_tip
    {A u v : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u≠v)
    (hρ : 0≤ρ) (hC : 0≤C₁*ρ) (hS : C₁*ρ≤S) :
    d8InternalAiryUnitAxis D u C₁ ρ ∩ d8InternalAiryUnitAxis D v C₁ ρ = {A} := by
  have hm (w : ℂ) (hw : ‖w‖=1) {t : ℝ} (ht : t∈Icc 0 (C₁*ρ)) :
      w*(t:ℂ)∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_mul,hw,one_mul,Complex.norm_of_nonneg ht.1]
    exact ht.2.trans hS
  ext z
  constructor
  · rintro ⟨⟨⟨s,hs,hA⟩,_⟩,⟨⟨t,ht,hB⟩,_⟩⟩
    change D.Z (u*(s:ℂ))=z at hA
    change D.Z (v*(t:ℂ))=z at hB
    have he := congrArg (fun z => L (z-A)) (hA.trans hB.symm)
    rw [(D.right _ (hm u hu hs)).2,(D.right _ (hm v hv ht)).2] at he
    have heq : s=t := by
      simpa only [Complex.norm_mul,hu,hv,one_mul,Complex.norm_of_nonneg hs.1,
        Complex.norm_of_nonneg ht.1] using congrArg norm he
    have hs₀ : s=0 := by
      by_contra hs'
      have hsC : (s:ℂ)≠0 := by exact_mod_cast hs'
      have hh : (u-v)*(s:ℂ)=0 := by
        rw [sub_mul]
        have he' : u*(s:ℂ)=v*(s:ℂ) := by simpa only [heq] using he
        exact sub_eq_zero.mpr he'
      exact huv (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hsC))
    apply mem_singleton_iff.mpr
    rw [hs₀,Complex.ofReal_zero,mul_zero,D.zero] at hA
    exact hA.symm
  · intro hz
    have hz' : z=A := mem_singleton_iff.mp hz
    subst z
    have hTip (w : ℂ) : A∈d8InternalAiryUnitAxis D w C₁ ρ := by
      refine ⟨⟨0,⟨le_rfl,hC⟩,?_⟩,mem_closedBall_self hρ⟩
      change D.Z (w*((0:ℝ):ℂ))=A
      simpa only [Complex.ofReal_zero,mul_zero] using D.zero
    exact ⟨hTip u,hTip v⟩

private theorem actual_internalAiry_oblique_dir_arg (bank : Bool) :
    (cauchyAiryLensDirection bank).arg = if bank then 2*Real.pi/3 else -(2*Real.pi/3) := by
  have hRay : lensRay bank (1:ℝ)=lensPoint 1 bank (Real.pi/3) := by
    simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
  have h1 : cauchyAiryLensDirection bank=lensPoint 1 bank (Real.pi/3) := by
    simpa only [Complex.ofReal_one,mul_one] using (airyDirection_mul_eq_lensRay bank 1).trans hRay
  rw [h1,lensPoint_arg 1 bank (Real.pi/3) zero_lt_one (by positivity) le_rfl]
  cases bank <;> simp [lensAngle] <;> ring

theorem actual_internalAiry_direction_injective : Function.Injective actualInternalAiryDirection := by
  intro j k hk
  have h := congrArg Complex.arg hk
  rcases j with j|j <;> rcases k with k|k <;> cases j <;> cases k <;> first
    | rfl
    | exfalso
      simp only [actualInternalAiryDirection,Sum.elim_inl,Sum.elim_inr,
        Bool.false_eq_true,ite_false,ite_true,Complex.arg_one,Complex.arg_neg_one,
        actual_internalAiry_oblique_dir_arg] at h
      linarith only [h,Real.pi_pos]

/-- All different indexed internal interfaces of the same actual disk
can meet only at the common tip. Different disks are disjoint under
the strict physical center separation. Thus no internal/internal
hidden crossing is left in an event-free regular-height slab. -/
theorem actual_internalAiry_indexed_axes_inter_eq_tip
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (j k : Bool⊕Bool) (hjk : j≠k)
    (hρ : 0≤ρ) (hC : 0≤C₁*ρ) (hS : C₁*ρ≤S) :
    d8InternalAiryUnitAxis D (actualInternalAiryDirection j) C₁ ρ ∩
      d8InternalAiryUnitAxis D (actualInternalAiryDirection k) C₁ ρ = {A} := by
  have hUnit (i : Bool⊕Bool) : ‖actualInternalAiryDirection i‖=1 := by
    cases i with
    | inl s => cases s <;> simp [actualInternalAiryDirection]
    | inr s => exact cauchyAiryLensDirection_unit s
  exact actual_internalAiry_distinct_unit_axes_inter_eq_tip D (hUnit j) (hUnit k)
    (fun h => hjk (actual_internalAiry_direction_injective h)) hρ hC hS

/-- The two actual internal interface unions in opposite strictly
separated endpoint disks never meet. -/
theorem actual_internalAiry_opposite_disks_disjoint
    {A B : ℂ} {L₁ L₂ : ℂ→ℂ}
    {r₁ S₁ dlo₁ dhi₁ K₁ r₂ S₂ dlo₂ dhi₂ K₂ C₁ C₂ ρ₁ ρ₂ : ℝ}
    (D₁ : PhysicalEndpointInverseCertificate A L₁ r₁ S₁ dlo₁ dhi₁ K₁)
    (D₂ : PhysicalEndpointInverseCertificate B L₂ r₂ S₂ dlo₂ dhi₂ K₂)
    (hSep : ρ₁+ρ₂<‖B-A‖) :
    Disjoint (d8InternalAirySectorInterfaces D₁ C₁ ρ₁)
      (d8InternalAirySectorInterfaces D₂ C₂ ρ₂) := by
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  have hb₁ := d8InternalAirySectorInterfaces_subset_closedBall D₁ h₁
  have hb₂ := d8InternalAirySectorInterfaces_subset_closedBall D₂ h₂
  rw [mem_closedBall,dist_eq_norm] at hb₁ hb₂
  have h := norm_sub_le (z-A) (z-B)
  have he : (z-A)-(z-B)=B-A := by ring
  rw [he] at h
  linarith only [h,hb₁,hb₂,hSep]

/-- After eliminating the duplicate negative-axis description, the
three remaining artificial interfaces have no other interior K
contact. The distinct physical sphere crossings are handled at
their already enumerated event heights. -/
theorem actual_internalAiry_offCut_no_new_K_contact
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ b : ℝ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hρ : 0≤ρ) (hC : 0≤C₁*ρ) (hS : C₁*ρ≤S)
    (hAxis : curvedCut b χ ∩ ball A ρ =
      d8InternalAiryUnitAxis D (-1) C₁ ρ ∩ ball A ρ)
    {z : ℂ} (hz : z∈ball A ρ) (hK : z∈curvedCut b χ)
    (hI : z∈actualInternalAiryOffCutInterfaces D C₁ ρ) :
    z=A := by
  have hNeg : z∈d8InternalAiryUnitAxis D (-1) C₁ ρ := by
    have hh : z∈curvedCut b χ ∩ ball A ρ := ⟨hK,hz⟩
    rw [hAxis] at hh
    exact hh.1
  have hContact (j : Bool⊕Bool) (hj : (Sum.inl false : Bool⊕Bool)≠j)
      (hJ : z∈d8InternalAiryUnitAxis D (actualInternalAiryDirection j) C₁ ρ) : z=A := by
    have H := actual_internalAiry_indexed_axes_inter_eq_tip D (Sum.inl false) j hj hρ hC hS
    have hx : z∈d8InternalAiryUnitAxis D (actualInternalAiryDirection (Sum.inl false)) C₁ ρ ∩
        d8InternalAiryUnitAxis D (actualInternalAiryDirection j) C₁ ρ := ⟨hNeg,hJ⟩
    rw [H] at hx
    exact mem_singleton_iff.mp hx
  rcases hI with hPos|(hL|hR)
  · exact hContact (Sum.inl true) (by decide) hPos
  · rw [d8InternalAiryOblique_eq_unitAxis] at hL
    exact hContact (Sum.inr false) (by decide) hL
  · rw [d8InternalAiryOblique_eq_unitAxis] at hR
    exact hContact (Sum.inr true) (by decide) hR

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_offCut_no_new_K_contact

#print axioms Nuttall.DeficitI.actual_internalAiry_opposite_disks_disjoint

#print axioms Nuttall.DeficitI.actual_internalAiry_direction_injective
#print axioms Nuttall.DeficitI.actual_internalAiry_indexed_axes_inter_eq_tip

#print axioms Nuttall.DeficitI.actual_internalAiry_distinct_unit_axes_inter_eq_tip
