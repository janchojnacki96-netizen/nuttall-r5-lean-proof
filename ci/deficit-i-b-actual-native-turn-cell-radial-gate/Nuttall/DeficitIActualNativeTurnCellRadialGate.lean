import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitICauchyActualStoppedLipSources

namespace Nuttall.DeficitI
open Complex Set LensEndpointAngles
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The radial gate for the unchanged native D9 turn child. Its map
is the checked arclength inverse of the actual stopped parent after
that child's existing offset, not a new parametrization or an
image-based replacement of the native source. -/
theorem actual_native_turn_cell_radial_gate
    {A₀ : ℂ} {F : ℂ → ℂ} {R₀ S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R₀ S dlo dhi K)
    (side : Bool) (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (bank tip : Bool) (i : Fin (R bank ((Sum.inl (tip,false) : D8StoppedLipParent))).cells.count)
    (hLiteral : (R bank ((Sum.inl (tip,false) : D8StoppedLipParent))).StoppedRadialLiteral D side false ρ c₁ C₁ (2*(C₁*ρ))) :
    let W := R bank ((Sum.inl (tip,false) : D8StoppedLipParent))
    let j : D8StoppedArcIndex E M R := ⟨Sum.inr (bank,(Sum.inl (tip,false) : D8StoppedLipParent)),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let a := C₁*ρ
    let b := 2*a
    let P := fun t : ℝ => D.Z (lensTransition ρ c₁ C₁ side t)
    let y := fun t : ℝ => (P t).im
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let rad := fun s : ℝ => cauchyCurveArclengthInv w a (a/2) S (W.start i+s)
    MapsTo rad (Icc 0 W.length) (Icc a b) ∧
    ContinuousOn rad (Icc 0 W.length) ∧
    StrictMonoOn rad (Icc 0 W.length) ∧
    (∀ s∈Icc 0 W.length, A.point s=P (rad s)) ∧
    ContinuousOn y (Icc a b) ∧ ContinuousOn (deriv y) (Ioo a b) := by
  intro W j A a b P y w rad
  let RT := D.regular_lensTurn side hρ hc hC hSmall hdlo hdhi hCap
  let Slen := cauchyCurveArclength w a b
  have hCell : CauchyNativeParentArcCell A
      (cauchyCurveArclengthParam P w a (a/2) S)
      (cauchyCurveArclengthTangent w a (a/2) S) Slen
      (W.start i) (d8LensSubdivisionCurvature dlo dhi K ρ C₁) W.length :=
    CauchyPhysicalNativeArcRefinement.LiteralParent.cell hLiteral i
  have hParam (s : ℝ) (hs : s∈Icc 0 W.length) : W.start i+s∈Icc 0 Slen :=
    hCell.parentParameter_mem s (hCell.support.symm ▸ hs)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    exact RT.inverse_mem (hParam s hs)
  · intro s hs
    have hC' : ContinuousAt (cauchyCurveArclengthInv w a (a/2) S) (W.start i+s) :=
      (RT.inverse_hasStrictDerivAt (hParam s hs)).hasDerivAt.continuousAt
    have hInner : ContinuousAt (fun t : ℝ => W.start i+t) s :=
      (continuous_const.add continuous_id).continuousAt
    change ContinuousWithinAt (cauchyCurveArclengthInv w a (a/2) S ∘
      (fun t : ℝ => W.start i+t)) (Icc 0 W.length) s
    exact (hC'.comp hInner).continuousWithinAt
  · intro s hs t ht hst
    exact RT.inverse_strictMonoOn (hParam s hs) (hParam t ht) (by linarith only [hst])
  · intro s hs
    exact hCell.point (hCell.support.symm ▸ hs)
  · intro t ht
    have hj : HasDerivAt P (w t) t := RT.curve_deriv t (RT.compact_subset ht)
    have him : ContinuousAt (fun z : ℂ => z.im) (P t) := Complex.continuous_im.continuousAt
    exact (him.comp hj.continuousAt).continuousWithinAt
  · have hW : ContinuousOn w (Icc a b) :=
      RT.velocity_continuousOn.mono RT.compact_subset
    have hW' : ContinuousOn (fun t : ℝ => (w t).im) (Ioo a b) :=
      (Complex.continuous_im.comp_continuousOn hW).mono Ioo_subset_Icc_self
    apply hW'.congr
    intro t ht
    have hj : HasDerivAt P (w t) t :=
      RT.curve_deriv t (RT.compact_subset (Ioo_subset_Icc_self ht))
    have he : HasDerivAt y (w t).im t := by
      simpa only [y,Function.comp_def,Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hj
    exact he.deriv

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_cell_radial_gate
