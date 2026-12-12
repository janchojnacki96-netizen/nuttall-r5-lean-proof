import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIActualNativeHeightFinitePullbackCanonicalCollars
import Nuttall.DeficitICauchyLensParallelHeight

namespace Nuttall.DeficitI

open Complex Set Metric LensCommonCollar LensEndpointAngles LensHorizontalOverlap
open LensPhysicalOrientation RightStripBoundary LensEndpointActualLift
open EndpointPositivity AnalyticEndpointChart
noncomputable section
set_option autoImplicit false

/-- Turn cells use their literal arclength refinement. The auxiliary stop
argument of StoppedRadialLiteral disappears on its turn branch. -/
theorem D10ActualNativeGeometry.turn_native_finite_height_pullbacks
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let E := J.contour.E
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    ∀ bank tip (i : Fin (J.R bank (Sum.inl (tip,false))).cells.count),
      let j : D8StoppedArcIndex E J.N J.R :=
        ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩
      ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' Levels).Finite := by
  intro E A bank tip i
  have hUpper : Q.upper<Q.S := by
    unfold Scales.upper
    linarith only [Q.t₁_lt_S]
  have hCap : 2*(Q.C₁*ρ)<Q.S :=
    (J.stopLower bank).1.trans_lt ((J.stops bank).1.2.trans hUpper)
  cases tip
  · exact actual_native_turn_cell_finite_height_pullback (J.frame false).D (J.frame false).C
      (endpointLensUpper false bank) hρ hSmall hdlo hdhi hCap E J.N J.R bank false i
      (J.radial bank false).1 hLevels
  · exact actual_native_turn_cell_finite_height_pullback (J.frame true).D (J.frame true).C
      (endpointLensUpper true bank) hρ hSmall hdlo hdhi hCap E J.N J.R bank true i
      (J.radial bank false).2 hLevels

/-- The two actual parallel parents are graphs over physical height.
Only the horizontal model phase is used here, not the turning part. -/
theorem D10ActualNativeGeometry.parallel_parent_height_graph
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (bank tip : Bool) :
    ∃ x : ℝ→ℝ, ∀ z∈(J.N bank (Sum.inl (tip,true))).closedSource, z.re=x z.im := by
  classical
  let stop := if tip then J.stopU bank else J.stopL bank
  let m := Q.c₁*ρ
  let lo := 2*(Q.C₁*ρ)
  let γ := fun t : ℝ => (J.frame tip).D.Z (lensHorizontal m (endpointLensUpper tip bank) t)
  have hUpper : Q.upper≤Q.S := by
    unfold Scales.upper
    linarith only [Q.t₁_lt_S]
  have hStop : stop≤Q.S := by
    cases tip
    · exact (J.stops bank).1.2.le.trans hUpper
    · exact (J.stops bank).2.2.le.trans hUpper
  have hm : (0:ℝ) < m := mul_pos Q.c₁_pos hρ
  have hmlo : m<lo := by
    have h := mul_le_mul_of_nonneg_right hSmall hρ.le
    change Q.c₁*ρ<2*(Q.C₁*ρ)
    change 0<Q.c₁*ρ at hm
    nlinarith only [h,hm]
  have hincr {s t : ℝ} (hs : s∈Icc lo stop) (ht : t∈Icc lo stop)
      (hlt : s<t) : (γ s).im≠(γ t).im := by
    intro hh
    have h := d8PhysicalParallelLens_signedHeight_increment (J.frame tip).C
      (endpointLensUpper tip bank) hm.le hmlo hStop hs ht hlt.le
    change Q.my*(t-s)≤(-sideSign tip)*((γ t).im-(γ s).im) at h
    rw [hh,sub_self,mul_zero] at h
    exact (not_le_of_gt (mul_pos Q.my_pos (sub_pos.mpr hlt))) h
  have hInj : InjOn (fun t => (γ t).im) (Icc lo stop) := by
    intro r hr t ht hh
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact (hincr hr ht hlt) hh
    · exact (hincr ht hr hlt) hh.symm
  have hCarrier : (J.N bank (Sum.inl (tip,true))).closedSource = γ '' Icc lo stop := by
    cases tip
    · rw [(J.labels bank).lowerParallel]
      exact image_image _ _ _
    · rw [(J.labels bank).upperParallel]
      exact image_image _ _ _
  let x := fun y : ℝ => if hy : ∃ t∈Icc lo stop, (γ t).im=y
    then (γ (Classical.choose hy)).re else 0
  refine ⟨x,?_⟩
  intro z hz
  rw [hCarrier] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have hy : ∃ v∈Icc lo stop, (γ v).im=(γ t).im := ⟨t,ht,rfl⟩
  have hv := Classical.choose_spec hy
  have hEq : Classical.choose hy = t := hInj hv.1 ht hv.2
  change (γ t).re = (if hy' : ∃ v∈Icc lo stop, (γ v).im=(γ t).im
    then (γ (Classical.choose hy')).re else 0)
  rw [dif_pos hy,hEq]

/-- Literal graph witnesses for the two splices and central native parent. -/
theorem D10ActualNativeGeometry.middle_parent_height_graph
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (bank : Bool) (k : Option Bool) :
    ∃ x : ℝ→ℝ, ∀ z∈(J.N bank (Sum.inr k)).closedSource, z.re=x z.im := by
  have hGraph (x : ℝ→ℝ) (l r : ℝ)
      (h : (J.N bank (Sum.inr k)).closedSource = graphPoint x '' Icc l r) :
      ∃ x : ℝ→ℝ, ∀ z∈(J.N bank (Sum.inr k)).closedSource, z.re=x z.im := by
    refine ⟨x,?_⟩
    intro z hz
    rw [h] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    simp [graphPoint,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re]
  cases k with
  | none => exact hGraph _ _ _ (J.labels bank).centralMiddle
  | some side =>
    cases side
    · exact hGraph _ _ _ (J.labels bank).lowerMiddle
    · exact hGraph _ _ _ (J.labels bank).upperMiddle

private theorem move_native_height_fibre_certificate
    {A B : ℂ} {F G : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (hA : A=B) (hF : F=G) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B G r s dlo dhi K, D'.Z=D.Z := by
  subst B
  subst G
  exact ⟨D,rfl⟩

/-- For the actually chosen contour all native scalar arclength fibres are
finite. The oblique collars use the same canonical inverse after recentering
the record, not a graph hypothesis or an independently selected frame. -/
theorem D10ActualNativeGeometry.native_height_fibres_finite
    {Q : Scales} {dlo dhi X ρ R₀ speed count C E₀ : ℝ}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hE₀ : 0≤E₀) (hp : p∈saddleParamDomain C E₀) (hε : 0<p 6)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let E := J.contour.E
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    ∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' Levels).Finite := by
  intro E A
  have hCenterU : (E true).chart.tip=endpointPoint (p 0) (p 1) 1 := by
    change (J.frame true).E.chart.tip = endpointPoint (p 0) (p 1) 1
    rw [(J.frame true).center]
    apply Complex.ext <;>
      simp [endpointPoint,d8CircleCenter,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
  have hCenterL : (E false).chart.tip=endpointPoint (p 0) (p 1) (-1) := by
    change (J.frame false).E.chart.tip = endpointPoint (p 0) (p 1) (-1)
    rw [(J.frame false).center]
    apply Complex.ext <;>
      simp [endpointPoint,d8CircleCenter,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im]
  let κ := (Real.pi:ℂ)*I
  have hFU : d10FrameChart p true = chartL (supportH p 1) κ := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,κ]
  have hFL : d10FrameChart p false = chartL (supportH p (-1)) (-κ) := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,κ]
  obtain ⟨U,hU⟩ := move_native_height_fibre_certificate hCenterU hFU (J.frame true).D
  obtain ⟨L,hL⟩ := move_native_height_fibre_certificate hCenterL hFL (J.frame false).D
  have hR : 0<Q.R := (mul_pos Q.V_pos (Q.t₀_pos.trans Q.t₀_lt_t₁)).trans Q.physical_clearance
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hStop (tip k : Bool) : ((E tip).collar k).stop<(E tip).chart.R := by
    change (((J.frame tip).E).collar k).stop<((J.frame tip).E).chart.R
    rw [(J.frame tip).collarStop k,(J.frame tip).modelRadius]
    have hTop : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
    have hCap := (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hTop)
    have hn : 0≤Q.C₁*ρ := mul_nonneg Q.C₁_nonneg hρ.le
    linarith only [hCap,hn]
  have DP := (saddleParamDomain_inputs hE₀ hp).1
  exact actual_stopped_native_finite_height_pullback_with_canonical_collars
    E J.N J.R J.contour.hOut DP.a_nonneg DP.b_pos DP.u_pos DP.h_pos.le DP.R_pos
    hε hS hS hR hCenterU hStop hLevels U L
    ((J.frame true).Z_eq.trans hU.symm) ((J.frame false).Z_eq.trans hL.symm)
    (J.turn_native_finite_height_pullbacks hρ hSmall hdlo hdhi hLevels)
    (J.parallel_parent_height_graph hρ hSmall) J.middle_parent_height_graph

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.turn_native_finite_height_pullbacks
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.parallel_parent_height_graph
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.middle_parent_height_graph

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.native_height_fibres_finite
