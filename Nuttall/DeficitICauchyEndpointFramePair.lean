import Nuttall.DeficitICauchyLensEndpointOffContour

/-!
Cross-endpoint gaps for the two local physical D27 frames.
The reach uses only the model radii through each original collar stop.
Closed disks are included in an envelope for the geometric bound only;
they do not become new Cauchy sources.
-/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace CauchyLensEndpointAssemblyData

variable (E : CauchyLensEndpointAssemblyData)

/-- A finite radius bound comes from the actual chart derivative
and each collar's model stop, not its arclength bounding constant. -/
def collarReach (j : Bool) : ℝ :=
  (9/8 : ℝ)*‖E.chart.linear‖*(E.collar j).stop

def radialReach : ℝ := max E.ρ (max (E.collarReach true) (E.collarReach false))

theorem radius_le_radialReach : E.ρ≤E.radialReach := le_max_left _ _

theorem collarReach_le_radialReach (j : Bool) : E.collarReach j≤E.radialReach := by
  cases j
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

theorem collar_norm_sub_tip_le_reach (j : Bool) {s : ℝ} (hs : s∈Icc 0 (E.collar j).len) :
    ‖(E.collar j).point s-E.chart.tip‖≤E.radialReach := by
  let A := E.collar j
  have H := ((E.chart.rayData A.side).radius_bounds (A.curveIndex_local hs)).2
  rw [norm_mul,cauchyAiryLensDirection_unit,mul_one] at H
  calc
    ‖(E.collar j).point s-E.chart.tip‖ =
        ‖E.chart.point A.side (A.curveIndex s)-E.chart.tip‖ := by rw [A.point_index]
    _ ≤ (9/8 : ℝ)*‖E.chart.linear‖*A.curveIndex s := H
    _ ≤ E.collarReach j :=
      mul_le_mul_of_nonneg_left (A.curveIndex_mem hs).2 (by positivity)
    _ ≤ E.radialReach := E.collarReach_le_radialReach j

/-- Uniform version when the physical straight-model stops are no
later than the already chosen C₁ρ cutoffs. The caller supplies that
stop match; this lemma does not lengthen the straight portion. -/
theorem radialReach_le_of_model_stops {k K : ℝ}
    (hstop : ∀ j, (E.collar j).stop≤k*E.ρ)
    (hK : 1≤K) (hcap : (9/8 : ℝ)*‖E.chart.linear‖*k≤K) :
    E.radialReach≤K*E.ρ := by
  have h1 : E.ρ≤K*E.ρ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK E.ρ_pos.le
  have hc (j : Bool) : E.collarReach j≤K*E.ρ := calc
    _ ≤ (9/8 : ℝ)*‖E.chart.linear‖*(k*E.ρ) :=
      mul_le_mul_of_nonneg_left (hstop j) (by positivity)
    _ = ((9/8 : ℝ)*‖E.chart.linear‖*k)*E.ρ := by ring
    _ ≤ K*E.ρ := mul_le_mul_of_nonneg_right hcap E.ρ_pos.le
  exact max_le h1 (max_le (hc true) (hc false))

/-- The original D27 arclength bound also suffices without an
additional equality between the model stops and a common cutoff.
No part of a collar beyond its prescribed stop is used. -/
theorem radialReach_le_of_frame_length : E.radialReach≤(9/7 : ℝ)*(1+E.C)*E.ρ := by
  have hC : 1≤(9/7 : ℝ)*(1+E.C) := by linarith only [E.C_ge]
  have hcap (j : Bool) : E.collarReach j≤(9/7 : ℝ)*(1+E.C)*E.ρ := by
    let A := E.collar j
    have H₀ := ((E.chart.rayData A.side).radius_bounds A.start_mem).1
    have H₁ : (7/8 : ℝ)*‖E.chart.linear‖*A.start≤E.ρ := by
      simpa only [norm_mul,cauchyAiryLensDirection_unit,mul_one,A.circle_exit] using H₀
    have H₂ : (7/8 : ℝ)*‖E.chart.linear‖*(A.stop-A.start)≤A.len :=
      A.regular.length_bounds.1
    have H₃ : A.len≤E.C*E.ρ := E.len_bound j
    change (9/8 : ℝ)*‖E.chart.linear‖*A.stop≤(9/7 : ℝ)*(1+E.C)*E.ρ
    nlinarith only [H₁,H₂,H₃]
  exact max_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC E.ρ_pos.le)
    (max_le (hcap true) (hcap false))

private theorem signed_height_of_radius {w : ℂ} {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hw : ‖w-E.chart.tip‖≤E.radialReach) :
    σ*E.chart.tip.im-E.radialReach≤σ*w.im := by
  have H := abs_le.mp ((Complex.abs_im_le_norm (w-E.chart.tip)).trans hw)
  rw [Complex.sub_im] at H
  rcases hσ with h|h <;> rw [h] <;> linarith only [H.1,H.2]

theorem signed_height_of_parameter {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hout : 0≤σ*E.o.im)
    (i : CauchyLensEndpointPiece) {s : ℝ} (hs : s∈E.support i) :
    σ*E.chart.tip.im-E.radialReach≤σ*(E.point i s).im := by
  rcases i with j|j
  · apply E.signed_height_of_radius hσ
    change ‖E.cellPoint j s-E.chart.tip‖≤E.radialReach
    unfold cellPoint
    rw [cauchyLensCircleCellPatch_angular,cauchyCirclePoint_norm_sub_center E.o_unit E.ρ_pos.le]
    exact E.radius_le_radialReach
  · cases j with
    | none =>
      have hs' : 0<s := hs
      change σ*E.chart.tip.im-E.radialReach≤σ*(E.outRay s).im
      simp only [outRay,cauchyCircleOutRay,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_add]
      have hN := mul_nonneg hout (add_nonneg E.ρ_pos.le hs'.le)
      have hR : 0≤E.radialReach := E.ρ_pos.le.trans E.radius_le_radialReach
      nlinarith only [hN,hR]
    | some j =>
      exact E.signed_height_of_radius hσ (E.collar_norm_sub_tip_le_reach j hs)

/-- Closed source images lie in the same height half-plane, including
the limit points of the outward rays. -/
theorem signed_height_of_closedSource {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hout : 0≤σ*E.o.im) (i : CauchyLensEndpointPiece) {z : ℂ}
    (hz : z∈(E.analyticSource i).closedSource) :
    σ*E.chart.tip.im-E.radialReach≤σ*z.im := by
  let V : Set ℂ := {z | σ*E.chart.tip.im-E.radialReach≤σ*z.im}
  have hV : IsClosed V := isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)
  rw [E.analyticSource_closedSource] at hz
  have H : closure (E.point i '' E.support i)⊆V := closure_minimal (by
    rintro w ⟨s,hs,rfl⟩
    exact E.signed_height_of_parameter hσ hout i hs) hV
  exact H hz

/-- An envelope used only for geometry. The disk is not an extra
operator block or source of the Cauchy representation. -/
def closedEnvelope : Set ℂ :=
  closedBall E.chart.tip E.ρ ∪ ⋃ i, (E.analyticSource i).closedSource

theorem signed_height_of_closedEnvelope {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hout : 0≤σ*E.o.im) {z : ℂ} (hz : z∈E.closedEnvelope) :
    σ*E.chart.tip.im-E.radialReach≤σ*z.im := by
  rcases hz with h|h
  · rw [mem_closedBall,dist_eq_norm] at h
    exact E.signed_height_of_radius hσ (h.trans E.radius_le_radialReach)
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact E.signed_height_of_closedSource hσ hout i hi

end CauchyLensEndpointAssemblyData

/-- Positive vertical margin separates the two actual local frames,
including their disks and infinite outward rays. -/
theorem d8EndpointFrames_cross_gap (U L : CauchyLensEndpointAssemblyData)
    (hU : 0≤U.o.im) (hL : L.o.im≤0) {z w : ℂ}
    (hz : z∈U.closedEnvelope) (hw : w∈L.closedEnvelope) :
    U.chart.tip.im-L.chart.tip.im-(U.radialReach+L.radialReach)≤‖z-w‖ := by
  have hU' := U.signed_height_of_closedEnvelope (σ:=1) (Or.inl rfl)
    (by simpa only [one_mul] using hU) hz
  have hL' := L.signed_height_of_closedEnvelope (σ:= -1) (Or.inr rfl)
    (by simpa only [neg_one_mul] using (neg_nonneg.mpr hL)) hw
  have H := Complex.im_le_norm (z-w)
  rw [Complex.sub_im] at H
  simp only [one_mul] at hU'
  simp only [neg_one_mul] at hL'
  linarith only [H,hU',hL']

/-- In the actual two-tip geometry, a combined reach at most b
leaves gap at least b. The straight-model cutoffs and analytic
derivative caps are explicit physical inputs. -/
theorem d8PhysicalEndpointFrames_cross_gap (U L : CauchyLensEndpointAssemblyData)
    {b kU kL KU KL : ℝ}
    (hyU : U.chart.tip.im=b) (hyL : L.chart.tip.im= -b)
    (huU : U.o=I) (huL : L.o= -I)
    (hstopU : ∀ j, (U.collar j).stop≤kU*U.ρ)
    (hstopL : ∀ j, (L.collar j).stop≤kL*L.ρ)
    (hKU : 1≤KU) (hKL : 1≤KL)
    (hcapU : (9/8 : ℝ)*‖U.chart.linear‖*kU≤KU)
    (hcapL : (9/8 : ℝ)*‖L.chart.linear‖*kL≤KL)
    (hsmall : KU*U.ρ+KL*L.ρ≤b)
    {z w : ℂ} (hz : z∈U.closedEnvelope) (hw : w∈L.closedEnvelope) :
    b≤‖z-w‖ := by
  have H := d8EndpointFrames_cross_gap U L (by simp [huU]) (by simp [huL]) hz hw
  rw [hyU,hyL] at H
  have hRu := U.radialReach_le_of_model_stops hstopU hKU hcapU
  have hRl := L.radialReach_le_of_model_stops hstopL hKL hcapL
  linarith only [H,hRu,hRl,hsmall]

/-- The two local envelopes are disjoint once the verified reach
bound leaves a strictly positive vertical margin. -/
theorem d8EndpointFrames_disjoint (U L : CauchyLensEndpointAssemblyData)
    (hU : 0≤U.o.im) (hL : L.o.im≤0)
    (hsep : 0<U.chart.tip.im-L.chart.tip.im-(U.radialReach+L.radialReach)) :
    Disjoint U.closedEnvelope L.closedEnvelope := by
  refine Set.disjoint_left.2 fun z hz hw => ?_
  have H := d8EndpointFrames_cross_gap U L hU hL hz hw
  rw [sub_self,norm_zero] at H
  exact (not_le_of_gt hsep) H

abbrev CauchyEndpointPairPiece := Bool × CauchyLensEndpointPiece

/-- Only geometric source supports present in the two local D27
frames are used. The envelope disks introduce no source. -/
def d8EndpointPairSource (F : Bool → CauchyLensEndpointAssemblyData)
    (i : CauchyEndpointPairPiece) : CauchyAnalyticSource :=
  (F i.1).analyticSource i.2

private theorem endpointSource_point_mem_envelope (F : CauchyLensEndpointAssemblyData)
    (i : CauchyLensEndpointPiece) {s : ℝ} (hs : s∈(F.analyticSource i).support) :
    (F.analyticSource i).point s∈F.closedEnvelope :=
  Or.inr (mem_iUnion_of_mem i (subset_closure ⟨s,hs,rfl⟩))

/-- The joined 54 local pieces satisfy the geometric part of the D10
condition. Closed sources at the other endpoint are handled by
disjointness; same-endpoint anchors and all diagonals use D27. -/
theorem d8EndpointPair_normal_eventuallyOffContour
    (F : Bool → CauchyLensEndpointAssemblyData)
    (hCross : Disjoint (F true).closedEnvelope (F false).closedEnvelope)
    (ε : CauchyEndpointPairPiece → ℝ) (τ : ℝ) (i : CauchyEndpointPairPiece)
    (hε : ε i≠0) (hτ : τ≠0) :
    let A := d8EndpointPairSource F
    ∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ),
      (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
        ∉ ⋃ j, (A j).closedSource := by
  intro A
  have C : ∀ p q : Bool, p≠q → Disjoint (F p).closedEnvelope (F q).closedEnvelope := by
    intro p q hpq
    cases p <;> cases q
    · exact (hpq rfl).elim
    · exact hCross.symm
    · exact hCross
    · exact (hpq rfl).elim
  apply cauchyFiniteSources_normal_eventuallyOffContour A ε τ i hε hτ
  · filter_upwards [ae_restrict_mem (A i).support_measurable] with s hs
    exact fun _ hh => (F i.1).analyticSource_diagonal_normal_avoid i.2 hs hh
  · intro j hij
    by_cases hj : j.1=i.1
    · have hne : i.2≠j.2 := fun e => hij (Prod.ext hj e.symm)
      have hm : volume.restrict (A i).support=volume.restrict ((F i.1).interior i.2) := by
        change volume.restrict ((F i.1).analyticSource i.2).support=_
        rw [(F i.1).analyticSource_support,(F i.1).interior_restrict_eq]
      rw [hm]
      refine (ae_restrict_mem ((F i.1).interior_measurable i.2)).mono ?_
      intro s hs
      change ((F i.1).analyticSource i.2).point s∉((F j.1).analyticSource j.2).closedSource
      rw [hj]
      exact (F i.1).analyticSource_offdiag_anchor hne hs
    · refine (ae_restrict_mem (A i).support_measurable).mono ?_
      intro s hs hhit
      have hI : (A i).point s∈(F i.1).closedEnvelope :=
        endpointSource_point_mem_envelope (F i.1) i.2 hs
      have hJ : (A i).point s∈(F j.1).closedEnvelope :=
        Or.inr (mem_iUnion_of_mem j.2 hhit)
      exact Set.disjoint_left.1 (C i.1 j.1 (fun he => hj he.symm)) hI hJ

end

end Nuttall.DeficitI
