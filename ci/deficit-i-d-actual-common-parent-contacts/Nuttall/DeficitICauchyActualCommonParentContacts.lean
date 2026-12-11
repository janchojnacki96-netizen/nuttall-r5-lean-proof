import Nuttall.DeficitICauchyActualStoppedParentContacts
import Nuttall.DeficitICauchyActualIndexedOneBankContacts
import Nuttall.DeficitICauchyActualIndexedCollarIncidences
import Nuttall.DeficitICauchyActualIndexedCircleContact
import Nuttall.DeficitICauchyActualIndexedRayIncidences
import Nuttall.DeficitICauchyActualOppositeStoppedLips
import Nuttall.DeficitICauchyActualMiddleBanksDisjoint
import Nuttall.DeficitICauchyActualStoppedFramePair

/-! Close the entire finite parent-contact ledger for the two actual
stopped banks on one pair of physical phase charts and one common
scale. Every physical geometric family is derived on those exact
labels. Analytic inputs beyond geometry are not asserted. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

set_option maxHeartbeats 1200000 in
theorem d8ActualStoppedContour_has_finiteParentContacts
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dhi dlo b : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ b) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    (hρδ : ρ < q.my*q.t₀) (hClear : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀)
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (L.Z (-(t:ℂ))).im = L.Z (-(t:ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (U.Z (-(t:ℂ))).im = U.Z (-(t:ℂ)))
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Lip : Bool → Set ℂ)
    (hLip : ∀ right, Lip right =
      ((d8StoppedCollarCarrier E false right ∪ d8StoppedCollarCarrier E true right) ∪
        ⋃ i, (M right i).closedSource)) (stopL stopU : Bool → ℝ) :
    let w := d8AxisFixedWidth q
    let yL := (L.Z (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn U.Z) (-(q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := fun right => d8ActualOldHorizontalBank q L.Z false right ρ
    let xU := fun right u => d8ActualOldHorizontalBank q U.Z true right ρ (-u)
    let gL := fun right => joinedPhysical lL rL aL w ρ right χ (xL right)
    let gU := fun right y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) (xU right) (-y)
    let c := fun right y => χ y+sideSign right*ρ
    (Icc lL (-lU) ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀)) →
    (∀ right, D8StoppedLipLabelCarriers (M right) L.Z U.Z ρ q.c₁ q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) lL rL (-rU) (-lU)) →
    (∀ right, stopL right ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopL right ∧
      L.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) (stopL right)) =
        graphPoint (gL right) lL) →
    (∀ right, stopU right ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopU right ∧
      U.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) (stopU right)) =
        graphPoint (gU right) (-lU)) →
    let A := d8StoppedContourSource E M
    ∃ N : Set ℂ, N.Finite ∧
      ∀ i j, i ≠ j → (A i).closedSource ∩ (A j).closedSource ⊆ N := by
  classical
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c hBand H hStopL hStopU A
  let d := q.C₁*ρ
  let y₁ := -lU
  let r₁ := -rU
  let jL := endpointLensUpper false
  let jU := endpointLensUpper true
  let sL := fun right => ((E false).collar (jL right)).start
  let sU := fun right => ((E true).collar (jU right)).start
  let f := fun right => d8LipMiddleAbscissa rL r₁ (gL right) (c right) (gU right)
  have hG (right : Bool) : D8LipMiddleData (gL right) (c right) (gU right) lL rL r₁ y₁ :=
    d8ActualFixedWindow_middleData (ρ := ρ) DU DL hA hB hDepth χ right
  have hSpan : lL ≤ y₁ :=
    (hG false).lower_order.trans ((hG false).middle_order.le.trans (hG false).upper_order)
  have hδ : 0 < q.my*q.t₀ := mul_pos q.my_pos q.t₀_pos
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hBoundV : ‖U.Z₁ 0‖ ≤ q.V := DU.inverse_speed (mem_ball_self hS)
  have hmy : q.my ≤ q.V := by linarith only [DU.verticalTarget,hBoundV,q.V_pos]
  have hρb : ρ < b :=
    (hρδ.trans_le (mul_le_mul_of_nonneg_right hmy q.t₀_pos.le)).trans
      ((mul_lt_mul_of_pos_left (q.t₀_lt_t₁.trans q.t₁_lt_S) q.V_pos).trans_le hDepth)
  have hsL (right : Bool) : sL right ∈ Ioc 0 d := by
    refine ⟨((E false).collar (jL right)).start_pos,?_⟩
    have H' := ((E false).collar (jL right)).regular.ordered
    rwa [hCollarL (jL right)] at H'
  have hsU (right : Bool) : sU right ∈ Ioc 0 d := by
    refine ⟨((E true).collar (jU right)).start_pos,?_⟩
    have H' := ((E true).collar (jU right)).regular.ordered
    rwa [hCollarU (jU right)] at H'
  have htL (right : Bool) : stopL right ∈ Icc (2*d) q.upper :=
    ⟨(hStopL right).2.1.le,(hStopL right).1.2.le⟩
  have htU (right : Bool) : stopU right ∈ Icc (2*d) q.upper :=
    ⟨(hStopU right).2.1.le,(hStopU right).1.2.le⟩
  have hSeamL (right : Bool) :
      L.Z (lensHorizontal (q.c₁*ρ) (jL right) (stopL right)) = graphPoint (f right) lL := by
    have he : f right lL = gL right lL := (hG right).restrictions.1 ⟨le_rfl,(hG right).lower_order⟩
    simpa only [graphPoint,he] using (hStopL right).2.2
  have hSeamU (right : Bool) :
      U.Z (lensHorizontal (q.c₁*ρ) (jU right) (stopU right)) = graphPoint (f right) y₁ := by
    have he : f right y₁ = gU right y₁ := (hG right).restrictions.2.2 ⟨(hG right).upper_order,le_rfl⟩
    simpa only [graphPoint,he] using (hStopU right).2.2
  let mL := fun right => L.Z '' modelSupport ρ q.c₁ q.C₁ (sL right) (stopL right) (jL right)
  let mU := fun right => U.Z '' modelSupport ρ q.c₁ q.C₁ (sU right) (stopU right) (jU right)
  let J := fun right => graphPoint (f right) '' Icc lL y₁
  have hModel (right : Bool) : Lip right = (mL right ∪ mU right) ∪ J right :=
    (hLip right).trans ((H right).physical_lip_union_eq_model_middle (hG right) E hZL hZU
      (hCollarL (jL right)) (hCollarU (jU right)))
  have hBnk (y : ℝ) (hy : y ∈ Icc lL y₁) : f true y ≠ f false y := by
    have H' := (d8ActualFixedWindow_oppositeMiddle_disjoint DU DL hA hB hDepth hχL hχU hρ).1 y hy
    have hM : 0 < q.M := by unfold Scales.M; positivity [q.U_pos,q.μ_pos]
    have hα : 0 < min (q.c₁/q.M) 1 := lt_min (div_pos q.c₁_pos hM) (by norm_num)
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hα) hρ.1
    have hP : 0 < f true y-f false y := hp.trans_le H'
    exact ne_of_gt (sub_pos.mp hP)
  have hOppLip : Disjoint (Lip true) (Lip false) := by
    rw [hModel true,hModel false]
    exact d8ActualStoppedLips_opposite_disjoint DU DL hA hB hDepth hρ hSmall
      hBand hClear hSpan f sL sU stopL stopU hsL hsU htL htU hSeamL hSeamU hBnk
  have hOppFrame := d8ActualStoppedFrames_disjoint E U L DU DL hA hB hoU hoL
    hLinU hLinL hρU hρL hCollarU hCollarL hdhi hCbig hρ hDepth
  have hOne (right : Bool) := d8ActualStoppedLip_oneBank_parentContacts right U L DU DL
    hA hB hDepth hρ hdlo hdhi hSmall hBand hClear (hG right) (H right) (hStopL right) (hStopU right)
  choose NCont hNCont hCont using hOne
  let NCollar := fun right => ({L.Z (lensRay (jL right) d),U.Z (lensRay (jU right) d)} : Set ℂ)
  have hNCollar (right : Bool) : (NCollar right).Finite := (finite_singleton _).insert _
  have hCollar (right : Bool) :=
    d8ActualStoppedLip_collars_to_continuation_nodes right U L DU DL hA hB hDepth hρ hSmall
      hBand hClear (hG right) (H right) (htL right) (htU right) E hZL hZU
        (hCollarL (jL right)) (hCollarU (jU right))
  have hRays (tip right : Bool) (i : D8StoppedLipParent) :=
    d8ActualStoppedLip_rays_disjoint_continuations E right U L DU DL hA hB hoU hoL hLinU hLinL
      hρU hρL hDepth hρ hdhi hSmall hBand hδ.le (hG right) (H right)
        (htL right) (htU right) (hCollarL (jL right)) (hCollarU (jU right)) tip i
  let exit (tip right : Bool) : ℂ := if tip then U.Z (lensRay (jU right) (sU right))
    else L.Z (lensRay (jL right) (sL right))
  have hTipsU : 2*b ≤ ‖(E true).chart.tip-(E false).chart.tip‖ := by
    have h := Complex.im_le_norm ((E true).chart.tip-(E false).chart.tip)
    rw [Complex.sub_im,hA,hB] at h
    linarith only [h]
  have hTipsL : 2*b ≤ ‖(E false).chart.tip-(E true).chart.tip‖ := by
    rwa [norm_sub_rev]
  have hCircles (tip right : Bool) (k : Fin 24) :
      ((E tip).analyticSource (.inl k)).closedSource ∩ Lip right ⊆ {exit tip right} := by
    cases tip
    · let lipAt (r : ℝ) := ((L.Z '' modelSupport r q.c₁ q.C₁ (sL right) (stopL right) (jL right)) ∪
          (U.Z '' modelSupport r q.c₁ q.C₁ (sU right) (stopU right) (jU right))) ∪ J right
      have hEq : lipAt (E false).ρ = lipAt ρ := congrArg lipAt hρL
      have hStopEq : ((E false).collar (jL right)).stop = q.C₁*(E false).ρ :=
        (hCollarL (jL right)).trans (congrArg (fun r : ℝ => q.C₁*r) hρL).symm
      have H' : ((E false).analyticSource (.inl k)).closedSource ∩ lipAt (E false).ρ ⊆
          {L.Z (lensRay (jL right) (sL right))} :=
        d8ActualStoppedLip_each_nativeCircle_contact (E false) L DU (G := f right)
          (jL right) (jU right) hZL hStopEq hTipsL hDepth
          (Or.inr hB) hBand (by rwa [hρL]) (by rwa [hρL]) hdhi hSmall hCbig
          ((htL right).2.trans hSup.le) (by rw [hρL]; exact (htL right).1)
          (hsU right).1 (by rw [hρL]; exact (hsU right).2)
          ((htU right).2.trans hSup.le) (by rw [hρL]; exact (htU right).1) k
      have hExit : exit false right = L.Z (lensRay (jL right) (sL right)) := by simp [exit]
      rw [show Lip right = lipAt ρ from hModel right,← hEq,hExit]
      exact H'
    · let lipAt (r : ℝ) := ((U.Z '' modelSupport r q.c₁ q.C₁ (sU right) (stopU right) (jU right)) ∪
          (L.Z '' modelSupport r q.c₁ q.C₁ (sL right) (stopL right) (jL right))) ∪ J right
      have hModelU : Lip right = lipAt ρ := by
        change Lip right = (mU right ∪ mL right) ∪ J right
        rw [hModel right,Set.union_comm (mL right) (mU right)]
      have hEq : lipAt (E true).ρ = lipAt ρ := congrArg lipAt hρU
      have hStopEq : ((E true).collar (jU right)).stop = q.C₁*(E true).ρ :=
        (hCollarU (jU right)).trans (congrArg (fun r : ℝ => q.C₁*r) hρU).symm
      have H' : ((E true).analyticSource (.inl k)).closedSource ∩ lipAt (E true).ρ ⊆
          {U.Z (lensRay (jU right) (sU right))} :=
        d8ActualStoppedLip_each_nativeCircle_contact (E true) U DL (G := f right)
          (jU right) (jL right) hZU hStopEq hTipsU hDepth
          (Or.inl hA) hBand (by rwa [hρU]) (by rwa [hρU]) hdhi hSmall hCbig
          ((htU right).2.trans hSup.le) (by rw [hρU]; exact (htU right).1)
          (hsL right).1 (by rw [hρU]; exact (hsL right).2)
          ((htL right).2.trans hSup.le) (by rw [hρU]; exact (htL right).1) k
      have hExit : exit true right = U.Z (lensRay (jU right) (sU right)) := by simp [exit]
      rw [hModelU,← hEq,hExit]
      exact H'
  exact d8StoppedContour_finite_parentContacts E M Lip hLip NCont NCollar exit
    hNCont hNCollar hCont hCollar hOppLip hOppFrame hCircles hRays

end Nuttall.DeficitI
