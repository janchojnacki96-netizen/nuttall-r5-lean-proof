import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitICauchyJoinedGraphArclength

/-! A true parallel piece at one endpoint against the remote guarded
joined half. The near anchor and the two halves' actual common central
height, rather than an assumed common height overlap, give the gap. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- The local parallel end is at the actual C44 height Im Z(-t₀).
The positive near-half height span ties this anchor to the common
central height. The remote graph runs in its native signed height
direction and ends at that same height, so both original arclength
coordinates admit the separated physical Cauchy operators. -/
theorem PhysicalEndpointInverseCertificate.parallel_remoteJoined_crossOperators
    {q : Scales} {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ}
    {χ x : ℝ → ℝ}
    {R dlo dhi K ρ e yC eNear l u a w yR loR eR hiR BR KR : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R q.S dlo dhi K)
    (tipUpper parallelBank remoteBank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hρ : 0 < ρ) (hC₁ : 0 < q.C₁) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (he : e ∈ Icc (2*(q.C₁*ρ)) q.upper) (hNearPos : 0 < eNear)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper parallelBank
    let m := q.c₁*ρ
    let η := sideSign tipUpper
    let yA := (D.Z (-(q.t₀ : ℂ))).im
    (D.Z (lensHorizontal m j e)).im = yA →
    yA-η*eNear = yC →
    yR+η*eR = yC →
    let gR := if tipUpper then joinedPhysical l u a w ρ remoteBank χ x
      else fun y => joinedPhysical l u a w ρ remoteBank (fun z => χ (-z)) x (-y)
    CauchyRegularCurveData (d8GuardedGraphPoint gR η yR)
      (d8GuardedGraphVelocity gR η yR) (d8GuardedGraphAcceleration gR η yR)
      loR 0 eR hiR 1 KR (BR+1) →
    let d := q.C₁*ρ
    let vP := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let LP := cauchyCurveArclength vP (2*d) e
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r)) vP (2*d) (d/2) q.S
    let wP := cauchyCurveArclengthTangent vP (2*d) (d/2) q.S
    let vG := d8GuardedGraphVelocity gR η yR
    let LG := cauchyCurveArclength vG 0 eR
    let G := cauchyCurveArclengthParam (d8GuardedGraphPoint gR η yR) vG 0 loR hiR
    let wG := cauchyCurveArclengthTangent vG 0 loR hiR
    let cap := √(LP*LG)/(2*Real.pi*eNear)
    (∀ s ∈ Icc 0 LP, ∀ t ∈ Icc 0 LG, eNear ≤ ‖P s-G t‖) ∧
    ∃ U V : CauchyArcOp, ‖U‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LG) P G wG σ U ∧
      CauchyEndpointBlockRep (Icc 0 LG) (Icc 0 LP) G P wP τ V := by
  intro j m η yA hAnchor hNear hRemote gR HG d vP LP P wP vG LG G wG cap
  have hη : η = 1 ∨ η = -1 := C.sign
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hU : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have heS : e < q.S := he.2.trans_lt hU
  have HP := D.regular_lensParallel j hρ q.c₁_pos hC₁ hsmall hdlo hdhi he.1 heS
  have hPfin : CauchyFiniteArcData P wP LP := HP.arclengthParam.toFiniteArcData
  have hGfin : CauchyFiniteArcData G wG LG := (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hm : 0 ≤ m := mul_nonneg q.c₁_pos.le hρ.le
  have hlo : m < 2*d := by
    have H := mul_le_mul_of_nonneg_right hsmall hρ.le
    have H' := mul_pos q.c₁_pos hρ
    change q.c₁*ρ < 2*(q.C₁*ρ)
    nlinarith only [H,H']
  have hCentral : η*(yA-yC) = eNear := by
    rw [← hNear]
    calc
      _ = (η*η)*eNear := by ring
      _ = _ := by rw [hη₂,one_mul]
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      eNear ≤ ‖P s-G t‖ := by
    let i := cauchyCurveArclengthInv vP (2*d) (d/2) q.S s
    let k := cauchyCurveArclengthInv vG 0 loR hiR t
    have hi : i ∈ Icc (2*d) e := HP.inverse_mem hs
    have hk : k ∈ Icc 0 eR := HG.inverse_mem ht
    have he' : e ∈ Icc (2*d) e := ⟨he.1,le_rfl⟩
    have hI := d8PhysicalParallelLens_signedHeight_increment C j hm hlo heS.le hi he' hi.2
    rw [hAnchor] at hI
    have hhor := (d8LensTurn_parallel_modelJet_of_ge j hρ q.c₁_pos hC₁ hsmall hi.1).1
    have hPi : (P s).im = (D.Z (lensHorizontal m j i)).im := by
      change (D.Z (lensTransition ρ q.c₁ q.C₁ j i)).im = _
      rw [hhor]
    have hGim : (G t).im = yR+η*k := d8GuardedGraphPoint_im gR η yR k
    have hP : 0 ≤ η*((P s).im-yA) := by
      rw [hPi]
      have hn := mul_nonneg q.my_pos.le (sub_nonneg.mpr hi.2)
      change q.my*(e-i) ≤ (-η)*(yA-(D.Z (lensHorizontal m j i)).im) at hI
      linarith only [hI,hn]
    have hG : 0 ≤ η*(yC-(G t).im) := by
      rw [hGim,← hRemote]
      have H : η*(yR+η*eR-(yR+η*k)) = eR-k := by
        calc
          _ = (η*η)*(eR-k) := by ring
          _ = _ := by rw [hη₂,one_mul]
      rw [H]
      exact sub_nonneg.mpr hk.2
    have hPr : eNear ≤ η*(P s-G t).im := by
      rw [Complex.sub_im]
      linarith only [hCentral,hP,hG]
    refine hPr.trans ?_
    rcases hη with h | h
    · simpa only [h,one_mul] using Complex.im_le_norm (P s-G t)
    · simpa only [h,neg_one_mul] using
        (neg_le_abs (P s-G t).im).trans (Complex.abs_im_le_norm (P s-G t))
  exact ⟨hsep,cauchyEndpointSeparatedArcs_both hPfin hGfin hσ hτ hNearPos hsep⟩

end
end Nuttall.DeficitI
