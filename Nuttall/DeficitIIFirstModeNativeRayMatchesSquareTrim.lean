import Nuttall.DeficitIIFirstModeNativeRayFlux

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LowerEndpointGraph LensHorizontalOverlap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- The selected inverse of a native exterior ray height has only one
possible value. Therefore both square trim endpoints are the exact
affine endpoints in the native-ray flux theorem. -/
theorem firstMode_native_ray_affine_inverse_matches_trim
    (G : D10ActualStoppedContour)
    {a b ρ lo hi α β s₀ s₁ : ℝ} (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent : src.1=Sum.inl (tip,Sum.inr none))
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ρ)
    (hOut : (G.E tip).o=if tip then I else -I)
    (inv : ℝ→ℝ) (hα : α∈Ioo lo hi) (hβ : β∈Ioo lo hi)
    (hs₀ : s₀=min (inv α) (inv β)) (hs₁ : s₁=max (inv α) (inv β)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src
    let j := fun y : ℝ => if tip then y-b-ρ else -b-ρ-y
    (∀ y∈Ioo lo hi, (A.point (inv y)).im=y) →
    (∀ y∈Ioo lo hi, inv y=j y) ∧ s₀=min (j α) (j β) ∧ s₁=max (j α) (j β) := by
  intro A j hInv
  have hA : A=(G.E tip).analyticSource (Sum.inr none) := by
    change CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src=_
    rcases src with ⟨parent,child⟩
    change parent=Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hPoint (s : ℝ) : A.point s=(G.E tip).outRay s := by
    rw [hA]
    change cauchySeparatedLine ((G.E tip).outRay 0) (G.E tip).o s=_
    have he : (G.E tip).outRay s-(G.E tip).outRay 0=(s:ℂ)*(G.E tip).o := by
      simpa only [CauchyLensEndpointAssemblyData.outRay,sub_zero] using
        cauchyCircleOutRay_sub (G.E tip).chart.tip (G.E tip).o (G.E tip).ρ 0 s
    unfold cauchySeparatedLine
    rw [←he]
    ring
  have hHeight (s : ℝ) : (A.point s).im=if tip then b+ρ+s else -b-ρ-s := by
    rw [hPoint]
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    cases tip <;> simp [cartPoint,Complex.add_im,Complex.mul_im] <;> ring
  have he (y : ℝ) (hy : y∈Ioo lo hi) : inv y=j y := by
    have hh := hInv y hy
    rw [hHeight] at hh
    cases tip <;> simp only [j,Bool.false_eq_true,if_false,if_true] at hh ⊢ <;> linarith only [hh]
  exact ⟨he,by rw [hs₀,he α hα,he β hβ],by rw [hs₁,he α hα,he β hβ]⟩

end
end Nuttall.DeficitII
