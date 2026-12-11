import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitILensActualEndpointSupport

/-! The real turn and clipped parallel branch have their native
arclength supports in C's post-cancellation lens carrier. Keep the
exact common node, not a false positive gap at the diagonal seam. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

/-- Native, nondegenerate arclength pieces of either actual lens
bank. The parallel end is the actual chosen radial clip, and the
closed turn and parallel images share precisely their true seam. -/
theorem PhysicalEndpointInverseCertificate.turnParallel_native_carriers
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) < stop) (hS : stop < S) :
    let d := C₁*ρ
    let ℓ := lensTransition ρ c₁ C₁ bank
    let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let γ := fun t => D.Z (ℓ t)
    let LT := cauchyCurveArclength v d (2*d)
    let LP := cauchyCurveArclength v (2*d) stop
    let ΓT := cauchyCurveArclengthParam γ v d (d/2) S
    let ΓP := cauchyCurveArclengthParam γ v (2*d) (d/2) S
    (0 < LT ∧ 0 < LP) ∧
    (ΓT '' Icc 0 LT = D.Z '' (ℓ '' Icc d (2*d))) ∧
    (ΓP '' Icc 0 LP = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*d) stop)) ∧
    (ΓT 0 = D.Z (lensRay bank d) ∧ ΓT LT = ΓP 0 ∧
      ΓP LP = D.Z (lensHorizontal (c₁*ρ) bank stop)) ∧
    ((ΓT '' Icc 0 LT) ∩ (ΓP '' Icc 0 LP) = {ΓP 0}) := by
  intro d ℓ v γ LT LP ΓT ΓP
  have hD : 0 < d := mul_pos hC hρ
  have h2S : 2*d < S := hStop.trans hS
  have T := D.regular_lensTurn bank hρ hc hC hSmall hdlo hdhi h2S
  have P := D.regular_lensParallel bank hρ hc hC hSmall hdlo hdhi hStop.le hS
  have hm : 0 < (7/8 : ℝ)*dhi⁻¹ := by positivity
  have hLT : 0 < LT :=
    (mul_pos hm (by linarith only [hD] : 0 < 2*d-d)).trans_le T.length_bounds.1
  have hLP : 0 < LP := (mul_pos hm (sub_pos.mpr hStop)).trans_le P.length_bounds.1
  have hTImage : ΓT '' Icc 0 LT = D.Z '' (ℓ '' Icc d (2*d)) := by
    rw [← Set.image_comp D.Z ℓ (Icc d (2*d))]
    exact T.arclengthParam_image
  have hPImage : ΓP '' Icc 0 LP = D.Z '' (lensHorizontal (c₁*ρ) bank '' Icc (2*d) stop) := by
    calc
      _ = γ '' Icc (2*d) stop := P.arclengthParam_image
      _ = (fun t => D.Z (lensHorizontal (c₁*ρ) bank t)) '' Icc (2*d) stop := by
        apply Set.image_congr
        intro t ht
        exact congrArg D.Z (d8LensTurn_parallel_modelJet_of_ge bank hρ hc hC hSmall ht.1).1
      _ = _ := Set.image_comp D.Z (lensHorizontal (c₁*ρ) bank) (Icc (2*d) stop)
  have hFirst : ΓT 0 = D.Z (lensRay bank d) :=
    T.arclengthParam_endpoints.1.trans
      (congrArg D.Z (lensTransition_left_join ρ c₁ C₁ d bank hD le_rfl).1)
  have hSeam : ΓT LT = ΓP 0 :=
    D.turn_parallel_arclength_join bank hρ hc hC hSmall hdlo hdhi hStop.le hS
  have hLast : ΓP LP = D.Z (lensHorizontal (c₁*ρ) bank stop) :=
    P.arclengthParam_endpoints.2.trans
      (congrArg D.Z (d8LensTurn_parallel_modelJet_of_ge bank hρ hc hC hSmall hStop.le).1)
  refine ⟨⟨hLT,hLP⟩,hTImage,hPImage,⟨hFirst,hSeam,hLast⟩,?_⟩
  have hDen : 0 < ((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo := by
    unfold d8LensTurnSpeedCap
    positivity
  ext z
  constructor
  · rintro ⟨⟨s,hs,hTs⟩,⟨t,ht,hPt⟩⟩
    have hGap : (LT-s+t)/(((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo) ≤ ‖ΓP t-ΓT s‖ :=
      D.turn_parallel_arclength_touching_gap bank hρ hc hC hSmall hdlo hdhi hStop.le hS s hs t ht
    rw [hTs,hPt,sub_self,norm_zero] at hGap
    have hN := (div_le_iff₀ hDen).mp hGap
    have ht₀ : t=0 := by linarith only [hN,hs.2,ht.1]
    exact Set.mem_singleton_iff.mpr (hPt.symm.trans (congrArg ΓP ht₀))
  · intro hz
    have h := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨⟨LT,⟨hLT.le,le_rfl⟩,hSeam⟩,⟨0,⟨le_rfl,hLP.le⟩,rfl⟩⟩

/-- For the literal C collar, turn and clipped parallel model pieces,
combine their exact native-arclength images without a new topology
or arclength convention. -/
theorem d8NativeLipEnd_carrier_union
    {γF γT γP : ℝ → ℂ} {Zc : ℂ → ℂ}
    {ρ c₁ C₁ start stop LF LT LP : ℝ} {bank : Bool}
    (hF : γF '' Icc 0 LF = Zc '' (lensRay bank '' Icc start (C₁*ρ)))
    (hT : γT '' Icc 0 LT = Zc '' (lensTransition ρ c₁ C₁ bank '' Icc (C₁*ρ) (2*(C₁*ρ))))
    (hP : γP '' Icc 0 LP = Zc '' (lensHorizontal (c₁*ρ) bank '' Icc (2*(C₁*ρ)) stop)) :
    ((γF '' Icc 0 LF) ∪ (γT '' Icc 0 LT)) ∪ (γP '' Icc 0 LP) =
      Zc '' modelSupport ρ c₁ C₁ start stop bank := by
  rw [hF,hT,hP,modelSupport,Set.image_union,Set.image_union]

end Nuttall.DeficitI
