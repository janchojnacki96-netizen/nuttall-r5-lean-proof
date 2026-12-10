import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitICauchyNormalOffContour

/-!
Physical analytic sources and normal avoidance for the existing local
27-piece endpoint. The exclusions use the common angular partition
and the radial geometry of the attachments, not a reconstruction of
the private oriented block table.
-/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

private theorem finiteSourcePad_measurable {L : ℝ} {f : ℝ → ℂ}
    (h : ContinuousOn f (Icc 0 L)) : Measurable ((Icc 0 L).indicator f) := by
  classical
  convert h.measurable_piecewise (continuousOn_const (c:=(0:ℂ))) measurableSet_Icc using 1
  funext s
  by_cases hs : s∈Icc 0 L
  · rw [indicator_of_mem hs,piecewise_eq_of_mem _ _ _ hs]
  · rw [indicator_of_notMem hs,piecewise_eq_of_notMem _ _ _ hs]

/-- Outside its interval the analytic-source representative is padded
by zero; no smoothness of that artificial extension is needed. -/
private def endpointFiniteSource {γ v : ℝ → ℂ} {L : ℝ}
    (D : CauchyFiniteArcData γ v L) : CauchyAnalyticSource :=
  CauchyAnalyticSource.finiteArc (Icc 0 L) measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    ((Icc 0 L).indicator γ) ((Icc 0 L).indicator v)
    (finiteSourcePad_measurable D.continuousOn)
    (finiteSourcePad_measurable D.tangent_continuous) 1
    (fun s hs => by rw [indicator_of_mem hs,D.tangent_unit s hs])

namespace CauchyLensEndpointAssemblyData

variable (E : CauchyLensEndpointAssemblyData)

/-- Same 27 geometric pieces as the checked scalar matrix, with
actual measure support and tangent. -/
def analyticSource : CauchyLensEndpointPiece → CauchyAnalyticSource
  | .inl i => endpointFiniteSource (E.cellFinite i)
  | .inr none => CauchyAnalyticSource.ray (Ioi 0) measurableSet_Ioi Subset.rfl
      (E.outRay 0) E.o E.o_unit
  | .inr (some j) => endpointFiniteSource (E.collar j).finiteData

@[simp] theorem analyticSource_support (i : CauchyLensEndpointPiece) :
    (E.analyticSource i).support=E.support i := by
  rcases i with i|i
  · rfl
  · cases i <;> rfl

theorem analyticSource_point (i : CauchyLensEndpointPiece) :
    EqOn (E.analyticSource i).point (E.point i) (E.support i) := by
  intro t ht
  rcases i with i|i
  · exact indicator_of_mem ht (E.cellPoint i)
  · cases i with
    | none =>
      change cauchySeparatedLine (E.outRay 0) E.o t=E.outRay t
      have H : E.outRay t-E.outRay 0=(t:ℂ)*E.o := by
        simpa only [outRay,sub_zero] using cauchyCircleOutRay_sub E.chart.tip E.o E.ρ 0 t
      unfold cauchySeparatedLine
      rw [← H]
      ring
    | some j => exact indicator_of_mem ht (E.collar j).point

theorem analyticSource_tangent (i : CauchyLensEndpointPiece) :
    EqOn (E.analyticSource i).tangent (E.velocity i) (E.support i) := by
  intro t ht
  rcases i with i|i
  · exact indicator_of_mem ht (E.cellVel i)
  · cases i with
    | none => rfl
    | some j => exact indicator_of_mem ht (E.collar j).velocity

theorem analyticSource_closedSource (i : CauchyLensEndpointPiece) :
    (E.analyticSource i).closedSource=closure (E.point i '' E.support i) := by
  unfold CauchyAnalyticSource.closedSource
  rw [E.analyticSource_support]
  exact congrArg closure (Set.image_congr (E.analyticSource_point i))

private theorem analyticSource_cell_image (i : Fin 24) :
    (E.analyticSource (.inl i)).closedSource=E.cellPoint i '' Icc 0 (E.cellLen i) := by
  rw [E.analyticSource_closedSource]
  exact (isCompact_Icc.image_of_continuousOn (E.cellFinite i).continuousOn).isClosed.closure_eq

private theorem analyticSource_collar_image (j : Bool) :
    (E.analyticSource (.inr (some j))).closedSource=(E.collar j).point '' Icc 0 (E.collar j).len := by
  rw [E.analyticSource_closedSource]
  exact (isCompact_Icc.image_of_continuousOn (E.collar j).finiteData.continuousOn).isClosed.closure_eq

def interior : CauchyLensEndpointPiece → Set ℝ
  | .inl i => Ioo 0 (E.cellLen i)
  | .inr none => Ioi 0
  | .inr (some j) => Ioo 0 (E.collar j).len

theorem interior_subset (i : CauchyLensEndpointPiece) : E.interior i ⊆ E.support i := by
  rcases i with i|i
  · exact Ioo_subset_Icc_self
  · cases i
    · exact Subset.rfl
    · exact Ioo_subset_Icc_self

theorem interior_measurable (i : CauchyLensEndpointPiece) : MeasurableSet (E.interior i) := by
  rcases i with i|i
  · exact measurableSet_Ioo
  · cases i
    · exact measurableSet_Ioi
    · exact measurableSet_Ioo

theorem interior_restrict_eq (i : CauchyLensEndpointPiece) :
    (volume : Measure ℝ).restrict (E.interior i)=volume.restrict (E.support i) := by
  rcases i with i|i
  · exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  · cases i
    · rfl
    · exact Measure.restrict_congr_set Ioo_ae_eq_Icc

private def cut (j : ℕ) : ℝ := cauchyLensCircleCut E.α E.β j

private def cellParameter (i : Fin 24) (s : ℝ) : ℝ := E.cut i.val+s/E.ρ

private theorem cellParameter_eq (i : Fin 24) (s : ℝ) :
    E.cellPoint i s=cauchyCirclePoint E.chart.tip E.o E.ρ (E.cellParameter i s) :=
  cauchyLensCircleCellPatch_angular _ _ _ _ _ _ _

private theorem cellParameter_mem (i : Fin 24) {s : ℝ} (hs : s∈Icc 0 (E.cellLen i)) :
    E.cellParameter i s∈Icc (E.cut i.val) (E.cut (i.val+1)) := by
  unfold cellParameter cut
  constructor
  · exact le_add_of_nonneg_right (div_nonneg hs.1 E.ρ_pos.le)
  · rw [cauchyLensCircleCut_step]
    apply add_le_add_right
    apply (div_le_iff₀ E.ρ_pos).2
    simpa only [cellLen,cauchyLensCircleCellLen,mul_comm] using hs.2

private theorem cellParameter_interior (i : Fin 24) {s : ℝ} (hs : s∈Ioo 0 (E.cellLen i)) :
    E.cellParameter i s∈Ioo (E.cut i.val) (E.cut (i.val+1)) := by
  unfold cellParameter cut
  constructor
  · exact lt_add_of_pos_right _ (div_pos hs.1 E.ρ_pos)
  · rw [cauchyLensCircleCut_step]
    apply add_lt_add_right
    apply (div_lt_iff₀ E.ρ_pos).2
    simpa only [cellLen,cauchyLensCircleCellLen,mul_comm] using hs.2

private theorem cut_bounds (j : ℕ) (hj : j≤24) :
    E.cut j∈Icc 0 (2*Real.pi) := by
  have ha := E.angles.cut_monotone (Nat.zero_le j)
  have hb := E.angles.cut_monotone hj
  rw [(cauchyLensCircleCut_nodes E.α E.β).1] at ha
  rw [(cauchyLensCircleCut_nodes E.α E.β).2.2.2] at hb
  exact ⟨ha,hb⟩

private theorem cellParameter_global_interior (i : Fin 24) {s : ℝ}
    (hs : s∈Ioo 0 (E.cellLen i)) : E.cellParameter i s∈Ioo 0 (2*Real.pi) :=
  ⟨(E.cut_bounds i.val i.isLt.le).1.trans_lt (E.cellParameter_interior i hs).1,
    (E.cellParameter_interior i hs).2.trans_le (E.cut_bounds _ (Nat.succ_le_of_lt i.isLt)).2⟩

/-- The guarded target angle is interior to the full circle. The
closed source angle may be 2π, but only that endpoint wraps to 0. -/
private theorem angle_eq_of_physical_eq {θ φ : ℝ} (hθ : θ∈Ioo 0 (2*Real.pi))
    (hφ : φ∈Icc 0 (2*Real.pi))
    (heq : cauchyCirclePoint E.chart.tip E.o E.ρ θ=cauchyCirclePoint E.chart.tip E.o E.ρ φ) :
    θ=φ := by
  by_cases he : φ=2*Real.pi
  · have hPer : cauchyCirclePoint E.chart.tip E.o E.ρ φ =
        cauchyCirclePoint E.chart.tip E.o E.ρ 0 := by
      rw [he,cauchyCirclePoint,cauchyCirclePoint,← zero_add (2*Real.pi),periodic_circleMap]
    have hzero : (0:ℝ)∈Ico 0 (2*Real.pi) := ⟨le_rfl,by positivity⟩
    exact (hθ.1.ne' (cauchyLensCirclePoint_Ico_injOn E.o_unit E.ρ_pos
      ⟨hθ.1.le,hθ.2⟩ hzero (heq.trans hPer))).elim
  · exact cauchyLensCirclePoint_Ico_injOn E.o_unit E.ρ_pos ⟨hθ.1.le,hθ.2⟩
      ⟨hφ.1,lt_of_le_of_ne hφ.2 he⟩ heq

private theorem cellInterior_ne_node (i : Fin 24) {s : ℝ} (hs : s∈Ioo 0 (E.cellLen i))
    {j : ℕ} (hj : j≤24) :
    E.cellPoint i s≠cauchyCirclePoint E.chart.tip E.o E.ρ (E.cut j) := by
  rw [E.cellParameter_eq]
  intro H
  have he := E.angle_eq_of_physical_eq (E.cellParameter_global_interior i hs) (E.cut_bounds j hj) H
  have ha := E.cellParameter_interior i hs
  rw [he] at ha
  by_cases Hle : j ≤ i.val
  · exact (not_lt_of_ge (E.angles.cut_monotone Hle)) ha.1
  · exact (not_lt_of_ge (E.angles.cut_monotone (by omega : i.val+1 ≤ j))) ha.2

private theorem cellInterior_ne_cell {i j : Fin 24} (hij : i≠j) {s t : ℝ}
    (hs : s∈Ioo 0 (E.cellLen i)) (ht : t∈Icc 0 (E.cellLen j)) :
    E.cellPoint i s≠E.cellPoint j t := by
  rw [E.cellParameter_eq,E.cellParameter_eq]
  intro heq
  have hC := E.cellParameter_mem j ht
  have hC' : E.cellParameter j t∈Icc 0 (2*Real.pi) :=
    ⟨(E.cut_bounds j.val j.isLt.le).1.trans hC.1,
      hC.2.trans (E.cut_bounds _ (Nat.succ_le_of_lt j.isLt)).2⟩
  have he := E.angle_eq_of_physical_eq (E.cellParameter_global_interior i hs) hC' heq
  have H := E.cellParameter_interior i hs
  rw [he] at H
  rcases lt_or_gt_of_ne hij with h|h
  · have hf := E.angles.cut_monotone (Nat.succ_le_of_lt (show i.val < j.val from h))
    exact (not_lt_of_ge (hf.trans hC.1)) H.2
  · have hf := E.angles.cut_monotone (Nat.succ_le_of_lt (show j.val < i.val from h))
    exact (not_lt_of_ge (hC.2.trans hf)) H.1

private theorem cell_radius (i : Fin 24) (s : ℝ) :
    ‖E.cellPoint i s-E.chart.tip‖=E.ρ := by
  rw [E.cellParameter_eq]
  exact cauchyCirclePoint_norm_sub_center E.o_unit E.ρ_pos.le _ _

private theorem outRay_radius (t : ℝ) (ht : 0≤t) :
    ‖E.outRay t-E.chart.tip‖=E.ρ+t := by
  simp only [outRay,cauchyCircleOutRay,add_sub_cancel_left,norm_mul,E.o_unit,one_mul,
    norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg E.ρ_pos.le ht)]

private theorem outRay_chord (t : ℝ) (ht : 0≤t) :
    ‖E.outRay t-E.outRay 0‖=t := by
  have H : E.outRay t-E.outRay 0=(t:ℂ)*E.o := by
    simpa only [outRay,sub_zero] using cauchyCircleOutRay_sub E.chart.tip E.o E.ρ 0 t
  rw [H,norm_mul,E.o_unit,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

private theorem outRay_node_zero :
    E.outRay 0=cauchyCirclePoint E.chart.tip E.o E.ρ (E.cut 0) := by
  unfold cut outRay cauchyCircleOutRay cauchyCirclePoint
  simp only [add_zero,(cauchyLensCircleCut_nodes E.α E.β).1,
    circleMap_zero,ofReal_zero,zero_mul,exp_zero,mul_one]

private theorem collar_point_at_radius (j : Bool) {s : ℝ}
    (hs : s∈Icc 0 (E.collar j).len) (h : ‖(E.collar j).point s-E.chart.tip‖=E.ρ) :
    (E.collar j).point s=E.chart.point (E.collar j).side (E.collar j).start := by
  let A := E.collar j
  have he : ‖E.chart.point A.side (A.curveIndex s)-E.chart.tip‖=E.ρ := by
    rwa [A.point_index] at h
  have hi := (E.chart.rayData A.side).radius_strictMono.injOn
    (A.curveIndex_local hs) A.start_mem (he.trans A.circle_exit.symm)
  rw [A.point_index,hi]

private theorem collar_exterior_radius (j : Bool) {s : ℝ}
    (hs : s∈Ioo 0 (E.collar j).len) :
    E.ρ<‖(E.collar j).point s-E.chart.tip‖ := by
  let A := E.collar j
  have hs' : s∈Icc 0 A.len := Ioo_subset_Icc_self hs
  have ht : A.start<A.curveIndex s := by
    apply lt_of_le_of_ne (A.curveIndex_mem hs').1
    intro he
    have H := A.len_le_at_index hs'
    rw [← he,sub_self,mul_zero] at H
    exact (not_le_of_gt hs.1) H
  calc
    E.ρ = ‖E.chart.point A.side A.start-E.chart.tip‖ := A.circle_exit.symm
    _ < ‖E.chart.point A.side (A.curveIndex s)-E.chart.tip‖ :=
      (E.chart.rayData A.side).radius_strictMono A.start_mem (A.curveIndex_local hs') ht
    _ = ‖(E.collar j).point s-E.chart.tip‖ := by rw [A.point_index]

private theorem ray_collar_gap (j : Bool) {s t : ℝ}
    (hs : s∈Icc 0 (E.collar j).len) (ht : 0≤t) :
    E.ρ/2≤‖E.outRay t-(E.collar j).point s‖ := by
  let A := E.collar j
  have H := cauchyAiryLens_verticalRay_gap E.chart.R_nonneg E.chart.linear_ne_zero
    E.chart.anchor E.chart.deriv E.chart.close E.axis E.ρ_pos.le (A.curveIndex_local hs) ht A.side
  have hnon : 0≤(3/8:ℝ)*‖E.chart.linear‖*A.curveIndex s := by
    positivity [(A.curveIndex_local hs).1]
  have hL : E.ρ/2≤(E.ρ+t)/2+(3/8:ℝ)*‖E.chart.linear‖*A.curveIndex s := by
    linarith only [ht,hnon]
  exact hL.trans H

private theorem cellInterior_notMem_ray (i : Fin 24) {s : ℝ} (hs : s∈Ioo 0 (E.cellLen i)) :
    E.cellPoint i s∉(E.analyticSource (.inr none)).closedSource := by
  let p := E.cellPoint i s
  let d := ‖p-E.outRay 0‖
  have hne : p≠E.outRay 0 := by
    rw [E.outRay_node_zero]
    exact E.cellInterior_ne_node i hs (by omega : 0≤24)
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  apply (E.analyticSource (.inr none)).notMem_closedSource_of_lowerGap (δ:=d/2) (by positivity)
  intro t ht
  have ht' : 0<t := by simpa only [E.analyticSource_support,support,mem_Ioi] using ht
  rw [E.analyticSource_point _ (E.analyticSource_support _ ▸ ht)]
  change d/2≤‖E.outRay t-p‖
  by_cases h : t≤d/2
  · have H := norm_sub_le (E.outRay t-p) (E.outRay t-E.outRay 0)
    have Hsub : E.outRay t-p-(E.outRay t-E.outRay 0)=E.outRay 0-p := by ring
    rw [Hsub,E.outRay_chord t ht'.le,norm_sub_rev (E.outRay 0) p] at H
    change d≤‖E.outRay t-p‖+t at H
    linarith only [H,h]
  · have H := norm_sub_norm_le (E.outRay t-E.chart.tip) (p-E.chart.tip)
    rw [E.outRay_radius t ht'.le,show ‖p-E.chart.tip‖=E.ρ from E.cell_radius i s,
      sub_sub_sub_cancel_right] at H
    linarith only [H,h]

/-- Every local D27 anchor in an open arclength piece avoids every
other closed physical source. The only possible circle/lens or
circle/ray contacts are their prescribed partition nodes. -/
theorem analyticSource_offdiag_anchor {i j : CauchyLensEndpointPiece} (hij : i≠j)
    {s : ℝ} (hs : s∈E.interior i) :
    (E.analyticSource i).point s∉(E.analyticSource j).closedSource := by
  rw [E.analyticSource_point i (E.interior_subset i hs)]
  rcases i with i|i <;> rcases j with j|j
  · rw [E.analyticSource_cell_image]
    intro H
    obtain ⟨t,ht,he⟩ := H
    have hen : i≠j := fun e => hij (congrArg Sum.inl e)
    exact E.cellInterior_ne_cell hen hs ht he.symm
  · cases j with
    | none => exact E.cellInterior_notMem_ray i hs
    | some j =>
      rw [E.analyticSource_collar_image]
      intro H
      obtain ⟨t,ht,he⟩ := H
      change (E.collar j).point t=E.cellPoint i s at he
      have hR : ‖(E.collar j).point t-E.chart.tip‖=E.ρ := by rw [he,E.cell_radius]
      have hN : E.node j≤24 := by rcases E.node_values j with h|h <;> omega
      exact E.cellInterior_ne_node i hs hN (he.symm.trans
        ((E.collar_point_at_radius j ht hR).trans (E.join j)))
  · cases i with
    | none =>
      rw [E.analyticSource_cell_image]
      intro H
      obtain ⟨t,ht,he⟩ := H
      have hs' : 0<s := hs
      have hc := E.cell_radius j t
      change E.cellPoint j t=E.outRay s at he
      rw [he,E.outRay_radius s hs'.le] at hc
      linarith only [hs',hc]
    | some i =>
      rw [E.analyticSource_cell_image]
      intro H
      obtain ⟨t,ht,he⟩ := H
      have hR : E.ρ<‖(E.collar i).point s-E.chart.tip‖ := E.collar_exterior_radius i hs
      change E.cellPoint j t=(E.collar i).point s at he
      rw [← he,E.cell_radius] at hR
      exact (lt_irrefl _) hR
  · cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        apply (E.analyticSource (.inr (some j))).notMem_closedSource_of_lowerGap
          (δ:=E.ρ/2) (by positivity [E.ρ_pos])
        intro t ht
        have ht' : t∈Icc 0 (E.collar j).len := by
          simpa only [E.analyticSource_support,support] using ht
        rw [E.analyticSource_point _ (E.analyticSource_support _ ▸ ht),norm_sub_rev]
        exact E.ray_collar_gap j ht' (show 0<s from hs).le
    | some i =>
      have hs' : s∈Icc 0 (E.collar i).len := Ioo_subset_Icc_self hs
      cases j with
      | none =>
        apply (E.analyticSource (.inr none)).notMem_closedSource_of_lowerGap
          (δ:=E.ρ/2) (by positivity [E.ρ_pos])
        intro t ht
        rw [E.analyticSource_point _ (E.analyticSource_support _ ▸ ht)]
        have ht' : 0<t := by simpa only [E.analyticSource_support,support,mem_Ioi] using ht
        exact E.ray_collar_gap i hs' ht'.le
      | some j =>
        apply (E.analyticSource (.inr (some j))).notMem_closedSource_of_lowerGap
          (δ:=E.ρ/2) (by positivity [E.ρ_pos])
        intro t ht
        have ht' : t∈Icc 0 (E.collar j).len := by
          simpa only [E.analyticSource_support,support] using ht
        have he : (E.collar j).side≠(E.collar i).side := by
          rw [E.side,E.side]
          intro He
          apply hij
          exact congrArg (fun x : Bool => Sum.inr (some x)) He.symm
        rw [E.analyticSource_point _ (E.analyticSource_support _ ▸ ht)]
        exact cauchyEndpointCollars_gap (E.collar j) (E.collar i) he E.ρ_pos ht' hs'

/-- The diagonal of the real local frame misses its own closed image
on both signs, even for the finite zero-padded analytic sources. -/
theorem analyticSource_diagonal_normal_avoid (i : CauchyLensEndpointPiece)
    {s h : ℝ} (hs : s∈(E.analyticSource i).support) (hh : h≠0) :
    (E.analyticSource i).point s+(h:ℂ)*I*(E.analyticSource i).tangent s
      ∉(E.analyticSource i).closedSource := by
  rcases i with i|i
  · exact (E.analyticSource (.inl i)).normal_shortArc_miss (E.cellShort i) Subset.rfl
      (E.analyticSource_point (.inl i)) (E.analyticSource_tangent (.inl i)) hs hh
  · cases i with
    | some j =>
      exact (E.analyticSource (.inr (some j))).normal_shortArc_miss
        ((E.collar j).shortData (E.short j)) Subset.rfl
        (E.analyticSource_point (.inr (some j))) (E.analyticSource_tangent (.inr (some j))) hs hh
    | none =>
      have h₀ : E.o≠0 := norm_ne_zero_iff.mp (by rw [E.o_unit]; norm_num)
      apply (E.analyticSource (.inr none)).normal_affine_miss h₀ hh ?_ rfl
      intro t ht
      rw [E.analyticSource_point _ (E.analyticSource_support _ ▸ ht),
        E.analyticSource_point _ (E.analyticSource_support _ ▸ hs)]
      exact cauchyCircleOutRay_sub E.chart.tip E.o E.ρ s t

/-- All 27 pieces at one endpoint: the exact D10 off-contour
approach input. This theorem does not include the middle-lens
transition or other endpoint. -/
theorem normal_eventuallyOffContour (ε : CauchyLensEndpointPiece→ℝ) (τ : ℝ)
    (i : CauchyLensEndpointPiece) (hε : ε i≠0) (hτ : τ≠0) :
    ∀ᵐ s ∂volume.restrict (E.analyticSource i).support, ∀ᶠ h in 𝓝[>] (0:ℝ),
      (E.analyticSource i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(E.analyticSource i).tangent s
        ∉ ⋃ j, (E.analyticSource j).closedSource := by
  apply cauchyFiniteSources_normal_eventuallyOffContour E.analyticSource ε τ i hε hτ
  · filter_upwards [ae_restrict_mem (E.analyticSource i).support_measurable] with s hs
    exact fun _ hh => E.analyticSource_diagonal_normal_avoid i hs hh
  · intro j hij
    rw [E.analyticSource_support,← E.interior_restrict_eq i]
    exact (ae_restrict_mem (E.interior_measurable i)).mono
      (fun _ hs => E.analyticSource_offdiag_anchor hij.symm hs)

end CauchyLensEndpointAssemblyData

end
end Nuttall.DeficitI
