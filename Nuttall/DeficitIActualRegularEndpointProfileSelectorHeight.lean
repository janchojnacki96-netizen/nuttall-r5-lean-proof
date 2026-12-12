import Nuttall.DeficitIActualRegularEndpointProfileDiskClearance
import Nuttall.DeficitIActualStoppedLensSeamDepthFromTip

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap

/-- Every interior point of a literal regular collar/turn/parallel
parent lies on the correct strict side of the fixed-height middle
selector: short-radius cases use the actual seam depth, and a
parallel uses strict signed height monotonicity up to its exact stop. -/
theorem actual_regular_endpoint_profile_strict_selector_height
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (tip : Bool)
    {F F₁ F₂ Z₁ : ℂ→ℂ}
    (C : Chart Q (E tip).chart.tip F F₁ F₂ (E tip).chart.Z Z₁ (sideSign tip))
    {ρ t stop : ℝ} (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hTiny : Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀)
    (side : Bool) (piece : Option Bool) :
    let l := actualEndpointProfileModelPoint ρ Q.c₁ Q.C₁ side piece t
    let z := (E tip).chart.Z l
    l∈closedBall (0:ℂ) Q.S →
    ‖l‖=t →
    (piece≠some true → t≤2*(Q.C₁*ρ)) →
    (piece=some true → 2*(Q.C₁*ρ)≤t ∧ t<stop ∧
      lensHorizontal (Q.c₁*ρ) side stop∈closedBall (0:ℂ) Q.S ∧
      ((E tip).chart.Z (lensHorizontal (Q.c₁*ρ) side stop)).im=d8ActualStoppedLensSeam E Q tip) →
    (if tip then d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false) := by
  intro l z hl hNorm hCore hParallel
  have hsigned : sideSign tip * d8ActualStoppedLensSeam E Q tip < sideSign tip * z.im := by
    by_cases hp : piece=some true
    · obtain ⟨hT,hTS,hM,hZ⟩ := hParallel hp
      have hl' : l=lensHorizontal (Q.c₁*ρ) side t := by
        change actualEndpointProfileModelPoint ρ Q.c₁ Q.C₁ side piece t=_
        rw [hp]
        rfl
      have hIm : (lensHorizontal (Q.c₁*ρ) side stop).im=l.im := by
        rw [hl',lensHorizontal_im,lensHorizontal_im]
      have hC₁ : 0<Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
      have hA : Q.c₁*ρ<t := by
        nlinarith only [hT,mul_le_mul_of_nonneg_right hSmall hρ.le,
          mul_pos Q.c₁_pos hρ,mul_pos hC₁ hρ]
      have hAnti := lensHorizontal_strictAntiOn (Q.c₁*ρ) side (mul_nonneg Q.c₁_pos.le hρ.le)
      have hRe : (lensHorizontal (Q.c₁*ρ) side stop).re<l.re := by
        rw [hl']
        exact hAnti hA (hA.trans hTS) hTS
      have h := C.model_horizontal_signed_height_lt hM hl hIm hRe
      rwa [hZ] at h
    · have hDepth := actual_stopped_lens_seam_depth_of_inward_tip E Q tip C
      have hQ : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
      have hDist := C.distortion 0 (mem_closedBall_self hQ) l hl
      rw [C.zero,sub_zero,hNorm] at hDist
      have hStrict := hDist.trans_lt ((mul_le_mul_of_nonneg_left (hCore hp) Q.V_pos.le).trans_lt hTiny)
      have hIm := (Complex.abs_im_le_norm (z-(E tip).chart.tip)).trans_lt hStrict
      rw [Complex.sub_im] at hIm
      have hIm' := abs_lt.mp hIm
      cases tip
      · simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at hDepth ⊢
        linarith only [hDepth,hIm'.2]
      · simp only [sideSign,if_true,one_mul] at hDepth ⊢
        linarith only [hDepth,hIm'.1]
  cases tip
  · simpa only [Bool.false_eq_true,if_false,sideSign,neg_one_mul,neg_lt_neg_iff] using hsigned
  · simpa only [if_true,sideSign,one_mul] using hsigned

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_regular_endpoint_profile_strict_selector_height
