import Nuttall.DeficitIActualNativeTurnCellRadialGate
import Nuttall.DeficitIActualNativeTurnFragmentSignedIncidence

namespace Nuttall.DeficitI
open Complex Set Filter LensEndpointAngles
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- On one marked native turn fragment, the actual oriented normal
has the same plus/minus incident faces at every interior parameter.
The fixed band-edge graph is the selected physical graph in the
ordered band, with its actual velocity/height slope receipt. -/
theorem actual_native_turn_fragment_fixed_signed_incidence
    {A₀ : ℂ} {F : ℂ → ℂ} {R₀ S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A₀ F R₀ S dlo dhi K)
    (side : Bool) (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (bank tip : Bool) (i : Fin (R bank ((Sum.inl (tip,false) : D8StoppedLipParent))).cells.count)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (sL sR : ℝ) {n : ℕ} (x : Fin (n+2)→ℝ→ℝ) (e : Fin n) {α β : ℝ}
    (hCₓ : ∀ f, ContinuousOn (x f) (Ioo α β))
    (hOrder : ∀ y∈Ioo α β, StrictMono (fun f => x f y))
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
    let σ := d8StoppedContourOrientation circle kind j.1
    let mid := e.succ.castSucc
    sL < sR →
    Icc sL sR ⊆ Icc 0 W.length →
    σ≠0 →
    (∀ s∈Ioo sL sR, deriv y (rad s)≠0) →
    (∀ s∈Ioo sL sR, (A.point s).im∈Ioo α β ∧
      (A.point s).re=x mid (A.point s).im ∧
      ∃ xp : ℝ, HasDerivAt (x mid) xp (A.point s).im ∧
        (A.tangent s).re=xp*(A.tangent s).im) →
    ∃ plusFace minusFace : Fin (n+1), plusFace≠minusFace ∧ ∀ s∈Ioo sL sR,
      (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        A.point s+(((σ*h:ℝ):ℂ)*I)*A.tangent s ∈ physicalHorizontalStripFace x α β plusFace) ∧
      (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        A.point s+((((-σ)*h:ℝ):ℂ)*I)*A.tangent s ∈ physicalHorizontalStripFace x α β minusFace) := by
  intro W j A a b P y w rad σ mid hLR hSub hσ hNo hGraph
  let RT := D.regular_lensTurn side hρ hc hC hSmall hdlo hdhi hCap
  let Slen := cauchyCurveArclength w a b
  have hCell : CauchyNativeParentArcCell A
      (cauchyCurveArclengthParam P w a (a/2) S)
      (cauchyCurveArclengthTangent w a (a/2) S) Slen
      (W.start i) (d8LensSubdivisionCurvature dlo dhi K ρ C₁) W.length :=
    CauchyPhysicalNativeArcRefinement.LiteralParent.cell hLiteral i
  obtain ⟨hRad,hCont,_,_,_,_⟩ :=
    actual_native_turn_cell_radial_gate D side hρ hc hC hSmall hdlo hdhi hCap E M R bank tip i hLiteral
  let Q := Ioo sL sR
  let jv : ℝ → ℝ := fun s => σ*(w (rad s)).im
  have hQR : Q⊆Icc 0 W.length := fun s hs => hSub (Ioo_subset_Icc_self hs)
  have hMaps : MapsTo rad Q (Icc a b) := fun s hs => hRad (hQR hs)
  have hV : ContinuousOn w (Icc a b) :=
    RT.velocity_continuousOn.mono RT.compact_subset
  have hVW : ContinuousOn (w ∘ rad) Q := hV.comp (hCont.mono hQR) hMaps
  have hJ : ContinuousOn jv Q :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hVW)
  have hDer (s : ℝ) (hs : s∈Q) : deriv y (rad s)=(w (rad s)).im := by
    have hv : HasDerivAt P (w (rad s)) (rad s) :=
      RT.curve_deriv _ (RT.compact_subset (hMaps hs))
    have hj : HasDerivAt y (w (rad s)).im (rad s) := by
      simpa only [y,Function.comp_def,Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (rad s) hv
    exact hj.deriv
  have hJN (s : ℝ) (hs : s∈Q) : jv s≠0 := by
    change σ*(w (rad s)).im ≠ 0
    rw [← hDer s hs]
    exact mul_ne_zero hσ (hNo s hs)
  have hVeq (s : ℝ) (hs : s∈Q) :
      σ*(A.tangent s).im=‖w (rad s)‖⁻¹*jv s := by
    have he : A.tangent s = cauchyCurveUnitTangent (w (rad s)) :=
      hCell.tangent (hCell.support.symm ▸ hQR hs)
    rw [he,cauchyCurveUnitTangent,Complex.smul_im,smul_eq_mul]
    change σ*(‖w (rad s)‖⁻¹*(w (rad s)).im) = ‖w (rad s)‖⁻¹*(σ*(w (rad s)).im)
    ring
  have hVpos (s : ℝ) (hs : s∈Q) : 0<‖w (rad s)‖⁻¹ := by
    exact inv_pos.mpr (norm_pos_iff.mpr (RT.regular _ (RT.compact_subset (hMaps hs))))
  let s₀ := (sL+sR)/2
  have hs₀ : s₀∈Q := by change s₀∈Ioo sL sR; constructor <;> dsimp only [s₀] <;> linarith
  have hConn : IsPreconnected Q := (convex_Ioo sL sR).isPreconnected
  have hNe : e.castSucc≠e.succ := by
    intro he
    have hh := congrArg Fin.val he
    change e.val = e.val+1 at hh
    omega
  by_cases hAnchor : 0<jv s₀
  · refine ⟨e.castSucc,e.succ,hNe,?_⟩
    intro s hs
    have hS : 0<jv s := by
      by_contra! hnp
      obtain ⟨t,ht,h0⟩ := hConn.intermediate_value hs hs₀ hJ
        (show (0:ℝ)∈Icc (jv s) (jv s₀) from ⟨hnp,hAnchor.le⟩)
      exact hJN t ht h0
    have hSigned : 0<σ*(A.tangent s).im := by rw [hVeq s hs]; exact mul_pos (hVpos s hs) hS
    obtain ⟨hy,hx,xp,hxp,hTan⟩ := hGraph s hs
    have hAdj := actual_native_turn_fragment_signed_incident_faces E M R circle kind bank tip i
      s x e hCₓ hOrder hy hx hxp hTan hSigned.ne'
    change (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      A.point s+(((σ*h:ℝ):ℂ)*I)*A.tangent s ∈
        physicalHorizontalStripFace x α β (if 0<σ*(A.tangent s).im then e.castSucc else e.succ)) ∧
      (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        A.point s+((((-σ)*h:ℝ):ℂ)*I)*A.tangent s ∈
          physicalHorizontalStripFace x α β (if 0<σ*(A.tangent s).im then e.succ else e.castSucc)) at hAdj
    simpa only [if_pos hSigned] using hAdj
  · refine ⟨e.succ,e.castSucc,hNe.symm,?_⟩
    intro s hs
    have hS : jv s<0 := by
      by_contra! hnp
      obtain ⟨t,ht,h0⟩ := hConn.intermediate_value hs₀ hs hJ
        (show (0:ℝ)∈Icc (jv s₀) (jv s) from ⟨le_of_not_gt hAnchor,hnp⟩)
      exact hJN t ht h0
    have hSigned : σ*(A.tangent s).im<0 := by
      rw [hVeq s hs]
      exact mul_neg_of_pos_of_neg (hVpos s hs) hS
    obtain ⟨hy,hx,xp,hxp,hTan⟩ := hGraph s hs
    have hAdj := actual_native_turn_fragment_signed_incident_faces E M R circle kind bank tip i
      s x e hCₓ hOrder hy hx hxp hTan hSigned.ne
    change (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
      A.point s+(((σ*h:ℝ):ℂ)*I)*A.tangent s ∈
        physicalHorizontalStripFace x α β (if 0<σ*(A.tangent s).im then e.castSucc else e.succ)) ∧
      (∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        A.point s+((((-σ)*h:ℝ):ℂ)*I)*A.tangent s ∈
          physicalHorizontalStripFace x α β (if 0<σ*(A.tangent s).im then e.succ else e.castSucc)) at hAdj
    simpa only [if_neg (not_lt_of_gt hSigned)] using hAdj

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_fragment_fixed_signed_incidence
