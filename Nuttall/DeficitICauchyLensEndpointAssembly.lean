import Nuttall.DeficitICauchyLensEndpointBlock

/-!
# The 27-piece physical Cauchy boundary matrix at one lens endpoint

The data are the checked 24-circle partition, the exterior vertical ray
and the two true-arclength Airy collars. Only the local part up to the
cutoff is assembled. Shortness of each collar is an explicit input; the
longer-collar subdivision and the middle-lens pairings are not asserted.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace Nuttall.DeficitI

abbrev CauchyLensEndpointPiece := Sum (Fin 24) (Option Bool)

theorem cauchyLensEndpointPiece_card : Fintype.card CauchyLensEndpointPiece = 27 := by
  simp [CauchyLensEndpointPiece]

/-- Every input required by the local boundary assembly, with actual
physical collar attachments at the two checked ordered circle nodes. -/
structure CauchyLensEndpointAssemblyData where
  chart : CauchyLensEndpointChart
  ρ : ℝ
  ρ_pos : 0 < ρ
  o : ℂ
  o_unit : ‖o‖ = 1
  axis : 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent chart.linear) o
  α : ℝ
  β : ℝ
  angles : CauchyLensCircleAngles α β
  collar : Bool → CauchyLensEndpointCollar chart ρ
  side : ∀ j, (collar j).side = j
  node : Bool → ℕ
  node_values : ∀ j, node j = 8 ∨ node j = 16
  node_distinct : node true ≠ node false
  join : ∀ j, chart.point (collar j).side (collar j).start =
    cauchyCirclePoint chart.tip o ρ (cauchyLensCircleCut α β (node j))
  C : ℝ
  C_ge : 1 ≤ C
  len_bound : ∀ j, (collar j).len ≤ C*ρ
  short : ∀ j, (collar j).κ*(collar j).len ≤ 1

namespace CauchyLensEndpointAssemblyData

def cellLen (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :=
  cauchyLensCircleCellLen E.ρ E.α E.β i

def cellPoint (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :=
  cauchyLensCircleCellPatch E.chart.tip E.o E.ρ E.α E.β i

def cellVel (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :=
  cauchyCirclePatchVel (cauchyLensCircleCellRadial E.o E.α E.β i) E.ρ 1

def outRay (E : CauchyLensEndpointAssemblyData) :=
  cauchyCircleOutRay E.chart.tip E.o E.ρ

def support (E : CauchyLensEndpointAssemblyData) : CauchyLensEndpointPiece → Set ℝ
  | .inl i => Icc 0 (E.cellLen i)
  | .inr none => Ioi 0
  | .inr (some j) => Icc 0 (E.collar j).len

def point (E : CauchyLensEndpointAssemblyData) : CauchyLensEndpointPiece → ℝ → ℂ
  | .inl i => E.cellPoint i
  | .inr none => E.outRay
  | .inr (some j) => (E.collar j).point

def velocity (E : CauchyLensEndpointAssemblyData) : CauchyLensEndpointPiece → ℝ → ℂ
  | .inl i => E.cellVel i
  | .inr none => fun _ => E.o
  | .inr (some j) => (E.collar j).velocity

def projection (E : CauchyLensEndpointAssemblyData) : CauchyLensEndpointPiece → CauchyArcOp
  | .inl i => cauchyArcL2Projection (E.cellLen i)
  | .inr none => cauchyLpSupportProjection (volume : Measure ℝ) (measurableSet_Ioi (a := 0))
  | .inr (some j) => cauchyArcL2Projection (E.collar j).len

theorem cellShort (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :
    CauchyArcData (E.cellPoint i) (E.cellVel i) E.ρ⁻¹ (E.cellLen i) :=
  E.angles.cell_shortArc E.ρ_pos E.o_unit i

theorem cellFinite (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :
    CauchyFiniteArcData (E.cellPoint i) (E.cellVel i) (E.cellLen i) :=
  (E.cellShort i).toFiniteArcData

def cap (E : CauchyLensEndpointAssemblyData) : ℝ := 104*E.C

private theorem cellLen_le (E : CauchyLensEndpointAssemblyData) (i : Fin 24) :
    E.cellLen i ≤ E.C*E.ρ := by
  have H := (E.angles.cell_length_bounds E.ρ_pos.le i).2
  have Hp : Real.pi/4 ≤ E.C := (by linarith only [Real.pi_lt_four] : Real.pi/4 ≤ 1).trans E.C_ge
  exact H.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left Hp E.ρ_pos.le)

private theorem Cap_finite (E : CauchyLensEndpointAssemblyData) {L M δ : ℝ}
    (_hL : 0 ≤ L) (hM : 0 ≤ M) (hA : L ≤ E.C*E.ρ) (hB : M ≤ E.C*E.ρ)
    (hgap : E.ρ/104 ≤ δ) : √(L*M)/(2*Real.pi*δ) ≤ E.cap := by
  have hC : 0 < E.C := zero_lt_one.trans_le E.C_ge
  have hδ : 0 < δ := (by positivity [E.ρ_pos] : 0 < E.ρ/104).trans_le hgap
  have hCP : 0 ≤ E.C*E.ρ := mul_nonneg hC.le E.ρ_pos.le
  have hm := Real.sqrt_le_sqrt (mul_le_mul hA hB hM hCP)
  rw [← pow_two,Real.sqrt_sq hCP] at hm
  have hp : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hi := mul_le_mul_of_nonneg_right hp hδ.le
  have hcut : E.ρ ≤ 104*δ := by linarith only [hgap]
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi*δ)).2
  unfold cap
  have hc := mul_le_mul_of_nonneg_left (show E.ρ ≤ 104*(2*Real.pi*δ) by linarith only [hcut,hi]) hC.le
  nlinarith only [hm,hc]

private theorem Cap_mixed (E : CauchyLensEndpointAssemblyData) {L δ : ℝ}
    (_hL : 0 ≤ L) (hA : L ≤ E.C*E.ρ) (hgap : E.ρ/104 ≤ δ) :
    √(4*L/δ)/(2*Real.pi) ≤ E.cap := by
  have hC : 0 < E.C := zero_lt_one.trans_le E.C_ge
  have hδ : 0 < δ := (by positivity [E.ρ_pos] : 0 < E.ρ/104).trans_le hgap
  have hcut : E.ρ ≤ 104*δ := by linarith only [hgap]
  have h1 : 4*L/δ ≤ 416*E.C := by
    apply (div_le_iff₀ hδ).2
    have H := mul_le_mul_of_nonneg_left hcut hC.le
    nlinarith only [hA,H]
  have h2 : (416:ℝ)*E.C ≤ E.cap^2 := by
    unfold cap
    nlinarith only [E.C_ge,mul_nonneg (sub_nonneg.mpr E.C_ge) hC.le]
  have hD := (Real.sqrt_le_sqrt (h1.trans h2))
  rw [Real.sqrt_sq (by unfold cap; positivity)] at hD
  have hp : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  exact (div_le_self (Real.sqrt_nonneg _) hp).trans hD

private theorem cap_ge (E : CauchyLensEndpointAssemblyData) : (9/2 : ℝ) ≤ E.cap := by
  unfold cap
  linarith only [E.C_ge]

private theorem paired_circle_angle_mem (E : CauchyLensEndpointAssemblyData) (j : Fin 24) {s : ℝ}
    (hs : s ∈ Icc 0 (E.cellLen j)) :
    cauchyLensCircleCut E.α E.β j.val+s/E.ρ ∈ Icc (cauchyLensCircleCut E.α E.β j.val)
      (cauchyLensCircleCut E.α E.β (j.val+1)) := by
  rw [cauchyLensCircleCut_step]
  exact ⟨le_add_of_nonneg_right (div_nonneg hs.1 E.ρ_pos.le),
    add_le_add (le_refl _) ((div_le_iff₀ E.ρ_pos).2
      (by simpa only [cellLen,cauchyLensCircleCellLen,mul_comm] using hs.2))⟩

private theorem circle_touch_both (E : CauchyLensEndpointAssemblyData) {i j : Fin 24}
    (hij : j.val = i.val+1 ∨ (i.val = 23 ∧ j.val = 0))
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Icc 0 (E.cellLen j))
        (E.cellPoint i) (E.cellPoint j) (E.cellVel j) σ T ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen j)) (Icc 0 (E.cellLen i))
        (E.cellPoint j) (E.cellPoint i) (E.cellVel i) τ U := by
  obtain ⟨T,ht,hT⟩ := cauchyEndpointTouchingArcs (E.cellFinite i) (E.cellFinite j) true false hσ
    (by norm_num : (0:ℝ) < 1/2) (fun s hs t ht => by
      exact E.angles.cell_adjacent_touching E.ρ_pos E.o_unit hij hs ht)
  obtain ⟨U,hu,hU⟩ := cauchyEndpointTouchingArcs (E.cellFinite j) (E.cellFinite i) false true hτ
    (by norm_num : (0:ℝ) < 1/2) (fun t ht s hs => by
      rw [norm_sub_rev,add_comm]
      exact E.angles.cell_adjacent_touching E.ρ_pos E.o_unit hij hs ht)
  norm_num at ht hu
  exact ⟨T,U,ht.trans (by linarith only [E.cap_ge]),hu.trans (by linarith only [E.cap_ge]),hT,hU⟩

private theorem circle_ordered_both (E : CauchyLensEndpointAssemblyData) {i j : Fin 24}
    (hij : i.val < j.val) {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Icc 0 (E.cellLen j))
        (E.cellPoint i) (E.cellPoint j) (E.cellVel j) σ T ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen j)) (Icc 0 (E.cellLen i))
        (E.cellPoint j) (E.cellPoint i) (E.cellVel i) τ U := by
  by_cases h : j.val = i.val + 1
  · exact E.circle_touch_both (Or.inl h) hσ hτ
  by_cases hw : j.val = 23 ∧ i.val = 0
  · obtain ⟨U,T,hU,hT,hUr,hTr⟩ := E.circle_touch_both (Or.inr hw) hτ hσ
    exact ⟨T,U,hT,hU,hTr,hUr⟩
  have hN : i.val+1 < j.val := by omega
  have hW : 0 < i.val ∨ j.val+1 < 24 := by
    have hJ := j.isLt
    omega
  have H (s : ℝ) (hs : s ∈ Icc 0 (E.cellLen i)) (t : ℝ) (ht : t ∈ Icc 0 (E.cellLen j)) :
      E.ρ/32 ≤ ‖E.cellPoint i s-E.cellPoint j t‖ := by
    unfold cellPoint
    rw [cauchyLensCircleCellPatch_angular,cauchyLensCircleCellPatch_angular]
    exact E.angles.cell_nonneighbor_gap E.o_unit E.ρ_pos.le hN hW
      (E.paired_circle_angle_mem i hs) (E.paired_circle_angle_mem j ht)
  obtain ⟨T,U,hT,hU,hTr,hUr⟩ := cauchyEndpointSeparatedArcs_both (E.cellFinite i) (E.cellFinite j)
    hσ hτ (by positivity [E.ρ_pos] : 0 < E.ρ/32) H
  have hC := E.Cap_finite (E.cellFinite i).length_nonneg (E.cellFinite j).length_nonneg
    (E.cellLen_le i) (E.cellLen_le j) (by linarith only [E.ρ_pos] : E.ρ/104 ≤ E.ρ/32)
  exact ⟨T,U,hT.trans hC,hU.trans hC,hTr,hUr⟩

private theorem circle_ordered (E : CauchyLensEndpointAssemblyData) {i j : Fin 24}
    (hij : i ≠ j) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Icc 0 (E.cellLen j))
        (E.cellPoint i) (E.cellPoint j) (E.cellVel j) σ T := by
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨T,_,ht,_,hT,_⟩ := E.circle_ordered_both (show i.val < j.val from h) hσ hσ
    exact ⟨T,ht,hT⟩
  · obtain ⟨_,U,_,hu,_,hU⟩ := E.circle_ordered_both (show j.val < i.val from h) hσ hσ
    exact ⟨U,hu,hU⟩

private theorem circle_collar_both (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (j : Bool)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Icc 0 (E.collar j).len)
        (E.cellPoint i) (E.collar j).point (E.collar j).velocity σ T ∧
      CauchyEndpointBlockRep (Icc 0 (E.collar j).len) (Icc 0 (E.cellLen i))
        (E.collar j).point (E.cellPoint i) (E.cellVel i) τ U := by
  by_cases h : i.val = E.node j
  · obtain ⟨T,U,ht,hu,hT,hU⟩ := cauchyEndpointCircleCollar_touching (E.collar j) E.angles E.ρ_pos
      E.o_unit i false (by simpa only [Bool.false_eq_true,ite_false,h] using E.join j) hσ hτ
    exact ⟨T,U,ht.trans E.cap_ge,hu.trans E.cap_ge,hT,hU⟩
  by_cases h' : i.val + 1 = E.node j
  · obtain ⟨T,U,ht,hu,hT,hU⟩ := cauchyEndpointCircleCollar_touching (E.collar j) E.angles E.ρ_pos
      E.o_unit i true (by simpa only [eq_self,ite_true,h'] using E.join j) hσ hτ
    exact ⟨T,U,ht.trans E.cap_ge,hu.trans E.cap_ge,hT,hU⟩
  have hN : E.node j = 0 ∨ E.node j = 8 ∨ E.node j = 16 := Or.inr (E.node_values j)
  have he : ¬ E.node j = 0 := by
    rcases E.node_values j with hEq | hEq <;> omega
  obtain ⟨T,U,ht,hu,hT,hU⟩ := cauchyEndpointCircleCollar_separated (E.collar j) E.angles E.ρ_pos
    E.o_unit hN (E.join j) i ⟨h',h,fun h => (he h).elim⟩ hσ hτ
  have H := E.Cap_finite (E.cellFinite i).length_nonneg (E.collar j).finiteData.length_nonneg
    (E.cellLen_le i) (E.len_bound j) (show E.ρ/104 ≤ E.ρ/104 from le_rfl)
  exact ⟨T,U,ht.trans H,hu.trans H,hT,hU⟩

private theorem outRay_affine (E : CauchyLensEndpointAssemblyData) :
    E.outRay = cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o := by
  funext t
  unfold outRay cauchyCircleOutRay cauchySeparatedLine
  push_cast
  ring

private theorem targetSupport_Ioc_to_Icc {R : Set ℝ} {γ η w : ℝ → ℂ}
    {L : ℝ} {σ : ℂ} {T : CauchyArcOp} (hT : CauchyEndpointBlockRep (Ioc 0 L) R γ η w σ T) :
    CauchyEndpointBlockRep (Icc 0 L) R γ η w σ T := by
  intro f
  exact (hT f).trans (indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc)

private theorem sourceSupport_Ioc_to_Icc {S : Set ℝ} {γ η w : ℝ → ℂ}
    {L : ℝ} {σ : ℂ} {T : CauchyArcOp} (hT : CauchyEndpointBlockRep S (Ioc 0 L) γ η w σ T) :
    CauchyEndpointBlockRep S (Icc 0 L) γ η w σ T := by
  intro f
  refine (hT f).trans (ae_of_all _ fun s => ?_)
  unfold cauchySeparatedPhysicalApply
  by_cases hs : s ∈ S
  · rw [indicator_of_mem hs,indicator_of_mem hs]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  · rw [indicator_of_notMem hs,indicator_of_notMem hs]

private theorem reverse_target_rep {R : Set ℝ} {γ η w : ℝ → ℂ}
    {L : ℝ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep (Icc 0 L) R (γ ∘ fun s => L-s) η w σ T) :
    CauchyEndpointBlockRep (Icc 0 L) R γ η w σ ((cauchyArcReverse L).toContinuousLinearMap.comp T) := by
  intro f
  have H := (cauchyArcReverse_measurePreserving L).quasiMeasurePreserving.ae_eq_comp (hT f)
  filter_upwards [cauchyArcReverse_ae L (T f),H] with s hS ht
  change cauchyArcReverse L (T f) s = _
  rw [hS]
  rw [show T f (L-s) = cauchySeparatedPhysicalApply (Icc 0 L) R (γ ∘ fun s => L-s) η w σ f (L-s) from ht]
  have hx : L-s ∈ Icc 0 L ↔ s ∈ Icc 0 L := by
    change s ∈ (fun t : ℝ => L-t) ⁻¹' Icc 0 L ↔ _
    rw [cauchyArcReverse_preimage_Icc]
  by_cases hs : s ∈ Icc 0 L
  · simp only [cauchySeparatedPhysicalApply,indicator_of_mem hs,indicator_of_mem (hx.2 hs),
      Function.comp_def,sub_sub_cancel]
  · simp only [cauchySeparatedPhysicalApply,indicator_of_notMem hs,indicator_of_notMem (fun h => hs (hx.1 h))]

private theorem reverse_source_rep {S : Set ℝ} {γ η w : ℝ → ℂ}
    {L : ℝ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep S (Icc 0 L) γ (η ∘ fun s => L-s) (w ∘ fun s => L-s) σ T) :
    CauchyEndpointBlockRep S (Icc 0 L) γ η w σ (T.comp (cauchyArcReverse L).toContinuousLinearMap) := by
  intro f
  let f' := cauchyArcReverse L f
  change (T f' : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [hT f'] with s hs
  rw [hs]
  by_cases ht : s ∈ S
  · simp only [cauchySeparatedPhysicalApply,indicator_of_mem ht,Function.comp_def]
    let K (t : ℝ) := cauchyArcCauchyScale σ * (w t/(η t-γ s))
    change (∫ t in Icc 0 L, K (L-t)*f' t) = ∫ t in Icc 0 L, K t*f t
    have H := (cauchyArcReverse_ae L f).filter_mono (ae_mono (Measure.restrict_le_self (s := Icc 0 L)))
    calc
      _ = ∫ t in Icc 0 L, K (L-t)*f (L-t) := integral_congr_ae (H.mono
        fun t ht => congrArg (fun x : ℂ => K (L-t)*x) ht)
      _ = _ := ((cauchyArcReverse_interval_measurePreserving L).integral_comp
        (measurableEmbedding_subLeft L) (fun u => K u*f u))
  · simp only [cauchySeparatedPhysicalApply,indicator_of_notMem ht]

private theorem unitReverse_le (L : ℝ) :
    ‖(cauchyArcReverse L).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖cauchyArcReverse L f‖ ≤ 1*‖f‖
  rw [LinearIsometry.norm_map,one_mul]

private theorem vertical_circle_touch_both (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    (r : Bool)
    (hjoin : (r = false → i = 0) ∧ (r = true → i = 23))
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Ioi 0) (E.cellPoint i) E.outRay (fun _ => E.o) σ T ∧
      CauchyEndpointBlockRep (Ioi 0) (Icc 0 (E.cellLen i)) E.outRay (E.cellPoint i) (E.cellVel i) τ U := by
  let L := E.cellLen i
  let X := cauchyEndpointFlip L r
  have hx : Continuous X := by
    cases r <;> unfold X cauchyEndpointFlip <;> simp only [eq_self,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  have hM : MapsTo X (Ioc 0 L) (Icc 0 L) := by
    intro s hs
    cases r
    · exact ⟨hs.1.le,hs.2⟩
    · exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1.le⟩
  have hG (s : ℝ) (hs : s ∈ Ioc 0 L) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (1/3 : ℝ)*(s+t) ≤ ‖E.outRay t-E.cellPoint i (X s)‖ := by
    cases r
    · obtain rfl := hjoin.1 rfl
      exact E.angles.vertical_cells_touching E.o_unit E.ρ_pos ht.le ⟨hs.1.le,hs.2⟩
    · obtain rfl := hjoin.2 rfl
      exact E.angles.vertical_lastCell_touching E.o_unit E.ρ_pos ht.le ⟨hs.1.le,hs.2⟩
  have hR : Continuous E.outRay := by rw [E.outRay_affine]; unfold cauchySeparatedLine; fun_prop
  have B := E.cellFinite i
  have hArc : ContinuousOn (E.cellPoint i ∘ X) (Ioc 0 L) := B.continuousOn.comp hx.continuousOn hM
  have hV : ContinuousOn (E.cellVel i ∘ X) (Ioc 0 L) := B.tangent_continuous.comp hx.continuousOn hM
  obtain ⟨T,ht,hT⟩ := d8CR_touching_operator measurableSet_Ioc measurableSet_Ioi
    (fun s hs => hs.1) (fun _ h => h) hArc hR.continuousOn continuousOn_const
    (fun _ _ => E.o_unit) hσ (by norm_num : (0:ℝ) < 1/3)
    (fun s hs t hT => by rw [Function.comp_apply,norm_sub_rev]; exact hG s hs t hT)
  obtain ⟨U,hu,hU⟩ := d8CR_touching_operator measurableSet_Ioi measurableSet_Ioc
    (fun _ h => h) (fun s hs => hs.1) hR.continuousOn hArc hV
    (fun s hs => B.tangent_unit _ (hM hs)) hτ (by norm_num : (0:ℝ) < 1/3)
    (fun t hT s hs => by rw [Function.comp_apply,add_comm]; exact hG s hs t hT)
  norm_num at ht hu
  have hcap : (3/2 : ℝ) ≤ E.cap := by linarith only [E.cap_ge]
  cases r
  · exact ⟨T,U,ht.trans hcap,hu.trans hcap,targetSupport_Ioc_to_Icc hT,sourceSupport_Ioc_to_Icc hU⟩
  · refine ⟨(cauchyArcReverse L).toContinuousLinearMap.comp T,
      U.comp (cauchyArcReverse L).toContinuousLinearMap,?_,?_,
      reverse_target_rep (targetSupport_Ioc_to_Icc hT),
      reverse_source_rep (sourceSupport_Ioc_to_Icc hU)⟩
    · have hN : ‖(cauchyArcReverse L).toContinuousLinearMap‖*‖T‖ ≤ ‖T‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (unitReverse_le L) (norm_nonneg T)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hN.trans (ht.trans hcap))
    · have hN : ‖U‖*‖(cauchyArcReverse L).toContinuousLinearMap‖ ≤ ‖U‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (unitReverse_le L) (norm_nonneg U)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hN.trans (hu.trans hcap))

private theorem vertical_circle_both (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.cellLen i)) (Ioi 0) (E.cellPoint i) E.outRay (fun _ => E.o) σ T ∧
      CauchyEndpointBlockRep (Ioi 0) (Icc 0 (E.cellLen i)) E.outRay (E.cellPoint i) (E.cellVel i) τ U := by
  by_cases h0 : i = 0
  · exact E.vertical_circle_touch_both i false ⟨fun _ => h0,fun h => Bool.noConfusion h⟩ hσ hτ
  by_cases h23 : i = 23
  · exact E.vertical_circle_touch_both i true ⟨fun h => Bool.noConfusion h,fun _ => h23⟩ hσ hτ
  have hi : i.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hj : i.val+1 ≠ 24 := fun h => h23 (Fin.ext (by omega))
  have hsep (s : ℝ) (hs : s ∈ Icc 0 (E.cellLen i)) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      E.ρ/64 ≤ ‖cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o t-E.cellPoint i s‖ := by
    rw [← E.outRay_affine,cellPoint,cauchyLensCircleCellPatch_angular,outRay]
    exact E.angles.vertical_cell_separated E.o_unit E.ρ_pos.le ht.le i hi hj (E.paired_circle_angle_mem i hs)
  obtain ⟨T,U,ht,hu,hT,hU⟩ := cauchySeparated_finite_line_both (E.cellFinite i)
    (by positivity [E.ρ_pos] : 0 < E.ρ/64) measurableSet_Ioi E.o_unit hσ hτ hsep
  have H := E.Cap_mixed (E.cellFinite i).length_nonneg (E.cellLen_le i)
    (by linarith only [E.ρ_pos] : E.ρ/104 ≤ E.ρ/64)
  rw [← E.outRay_affine] at hT hU
  exact ⟨T,U,ht.trans H,hu.trans H,hT,hU⟩

private theorem vertical_collar_both (E : CauchyLensEndpointAssemblyData) (i : Bool)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ E.cap ∧ ‖U‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (Icc 0 (E.collar i).len) (Ioi 0) (E.collar i).point E.outRay (fun _ => E.o) σ T ∧
      CauchyEndpointBlockRep (Ioi 0) (Icc 0 (E.collar i).len) E.outRay (E.collar i).point (E.collar i).velocity τ U := by
  obtain ⟨T,U,ht,hu,hT,hU⟩ := cauchyEndpointVerticalCollar_separated (E.collar i) E.ρ_pos
    E.o_unit E.axis hσ hτ
  have H := E.Cap_mixed (E.collar i).finiteData.length_nonneg (E.len_bound i)
    (by linarith only [E.ρ_pos] : E.ρ/104 ≤ E.ρ/2)
  have he : 4*(E.collar i).len/(E.ρ/2) = 8*(E.collar i).len/E.ρ := by field_simp [E.ρ_pos.ne']; ring
  rw [he] at H
  exact ⟨T,U,ht.trans H,hu.trans H,hT,hU⟩

/-- All 702 ordered off-diagonal entries are actual normalized Cauchy
rows in their original arclength coordinates, with a scale-free cap. -/
theorem offdiag (E : CauchyLensEndpointAssemblyData) {i j : CauchyLensEndpointPiece}
    (hij : i ≠ j) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (E.support i) (E.support j) (E.point i) (E.point j) (E.velocity j) σ T := by
  rcases i with i | (_ | i) <;> rcases j with j | (_ | j)
  · exact E.circle_ordered (fun h => hij (congrArg Sum.inl h)) hσ
  · obtain ⟨T,_,ht,_,hT,_⟩ := E.vertical_circle_both i hσ hσ
    exact ⟨T,ht,hT⟩
  · obtain ⟨T,_,ht,_,hT,_⟩ := E.circle_collar_both i j hσ hσ
    exact ⟨T,ht,hT⟩
  · obtain ⟨_,U,_,hu,_,hU⟩ := E.vertical_circle_both j hσ hσ
    exact ⟨U,hu,hU⟩
  · exact (hij rfl).elim
  · obtain ⟨_,U,_,hu,_,hU⟩ := E.vertical_collar_both j hσ hσ
    exact ⟨U,hu,hU⟩
  · obtain ⟨_,U,_,hu,_,hU⟩ := E.circle_collar_both j i hσ hσ
    exact ⟨U,hu,hU⟩
  · obtain ⟨T,_,ht,_,hT,_⟩ := E.vertical_collar_both i hσ hσ
    exact ⟨T,ht,hT⟩
  · have hs : (E.collar i).side ≠ (E.collar j).side := by
      rw [E.side,E.side]
      exact fun h => hij (congrArg (fun b => Sum.inr (some b)) h)
    obtain ⟨T,_,ht,_,hT,_⟩ := cauchyEndpointCollars_separated (E.collar i) (E.collar j) hs E.ρ_pos hσ hσ
    have H := E.Cap_finite (E.collar i).finiteData.length_nonneg (E.collar j).finiteData.length_nonneg
      (E.len_bound i) (E.len_bound j) (by linarith only [E.ρ_pos] : E.ρ/104 ≤ E.ρ/2)
    exact ⟨T,ht.trans H,hT⟩

private theorem finiteDiagonal_norm_le {γ v : ℝ → ℂ} {κ L : ℝ}
    (D : CauchyArcData γ v κ L) {ε τ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (h : ℝ) :
    ‖cauchyArcNormalOp D (ε : ℂ) (ε*τ) h‖ ≤ 4 := by
  let P := cauchyArcL2Projection L
  let A : CauchyArcOp := cauchyNormalOperator h ((ε : ℂ)*((ε*τ : ℝ) : ℂ)) (ε : ℂ)
  have he : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hp := cauchyArcL2Projection_norm_le L
  have ht : ε*τ = 1 ∨ ε*τ = -1 := by
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  have ha : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa only [he] using cauchyNormal_full_operator_norm_le h (ε : ℂ) (ε*τ) ht f
  have hpc : ‖P.comp (A.comp P)‖ ≤ 1 := by
    have H := (ContinuousLinearMap.opNorm_comp_le P (A.comp P)).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le A P) (norm_nonneg P))
    exact H.trans (by
      have hp' := mul_le_mul hp (mul_le_mul ha hp (norm_nonneg _) zero_le_one)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      simpa only [one_mul] using hp')
  have hs : ‖cauchyArcCauchyScale (ε : ℂ)‖ ≤ 1 := by
    rw [cauchyArcCauchyScale,norm_div,he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact (div_le_one (by positivity : 0 < 2*Real.pi)).2 (by linarith only [Real.pi_gt_three])
  have hr : ‖cauchyArcCauchyScale (ε : ℂ) • cauchyArcRemainderOp D ((ε*τ)*h)‖ ≤ 3 := by
    rw [norm_smul]
    have H : ‖cauchyArcRemainderOp D ((ε*τ)*h)‖ ≤ 3 := by
      exact (cauchyArcRemainderOp_norm_le D ((ε*τ)*h)).trans (by nlinarith only [D.short])
    simpa only [one_mul] using mul_le_mul hs H (norm_nonneg _) zero_le_one
  change ‖P.comp (A.comp P) + cauchyArcCauchyScale (ε : ℂ) • cauchyArcRemainderOp D ((ε*τ)*h)‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith only [hpc,hr])

private theorem finiteDiagonal_jump {γ v : ℝ → ℂ} {κ L : ℝ}
    (D : CauchyArcData γ v κ L) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    cauchyArcNormalOp D (ε : ℂ) (ε*1) 0 - cauchyArcNormalOp D (ε : ℂ) (ε*(-1)) 0 =
      cauchyArcL2Projection L := by
  rcases hε with rfl | rfl
  · simpa only [one_mul,Complex.ofReal_one,one_smul] using cauchyArcNormalOp_jump D 1
  · let P := cauchyArcL2Projection L
    have hp : (-1 : ℂ) • P = -P := by
      apply ContinuousLinearMap.ext
      intro f
      change (-1 : ℂ) • P f = -P f
      exact neg_one_smul ℂ _
    have H := cauchyArcNormalOp_jump D (-1)
    change _ = (-1 : ℂ) • P at H
    rw [hp] at H
    simpa only [P,mul_one,neg_mul,one_mul,neg_sub,neg_neg,Complex.ofReal_neg,Complex.ofReal_one] using
      congrArg (fun U : CauchyArcOp => -U) H

/-- All three diagonal types already have verified flat or curved
physical strong traces with arclength-oriented sides. -/
def diagonal (E : CauchyLensEndpointAssemblyData) (ε τ h : ℝ) : CauchyLensEndpointPiece → CauchyArcOp
  | .inl i => cauchyArcNormalOp (E.cellShort i) (ε : ℂ) (ε*τ) h
  | .inr none => cauchyRayOrientedDiagonalPadded ε τ h
  | .inr (some j) => cauchyArcNormalOp ((E.collar j).shortData (E.short j)) (ε : ℂ) (ε*τ) h

theorem diagonal_norm_le (E : CauchyLensEndpointAssemblyData) {ε τ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (h : ℝ) (i : CauchyLensEndpointPiece) :
    ‖E.diagonal ε τ h i‖ ≤ E.cap := by
  have hb : (4:ℝ) ≤ E.cap := by linarith only [E.cap_ge]
  rcases i with i | (_ | j)
  · exact (finiteDiagonal_norm_le (E.cellShort i) hε hτ h).trans hb
  · exact (cauchyRayOrientedDiagonalPadded_norm_le hε hτ h).trans (by linarith only [hb])
  · exact (finiteDiagonal_norm_le ((E.collar j).shortData (E.short j)) hε hτ h).trans hb

theorem diagonal_strongLimit (E : CauchyLensEndpointAssemblyData) (ε τ : ℝ)
    (i : CauchyLensEndpointPiece) (f : CauchyArcL2) :
    Tendsto (fun h => E.diagonal ε τ h i f) (𝓝[>] (0:ℝ)) (𝓝 (E.diagonal ε τ 0 i f)) := by
  rcases i with i | (_ | j)
  · exact cauchyArcNormalOp_strongLimit (E.cellShort i) (ε : ℂ) (ε*τ) f
  · exact cauchyRayOrientedDiagonalPadded_strongLimit ε τ f
  · exact cauchyArcNormalOp_strongLimit ((E.collar j).shortData (E.short j)) (ε : ℂ) (ε*τ) f

theorem diagonal_jump (E : CauchyLensEndpointAssemblyData) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (i : CauchyLensEndpointPiece) :
    E.diagonal ε 1 0 i-E.diagonal ε (-1) 0 i = E.projection i := by
  rcases i with i | (_ | j)
  · exact finiteDiagonal_jump (E.cellShort i) hε
  · exact cauchyRayOrientedDiagonalPadded_jump hε
  · exact finiteDiagonal_jump ((E.collar j).shortData (E.short j)) hε

/-- Values at the normal approach are actual physical diagonal integrals
at each positive height, with the original orientation and support. -/
theorem diagonal_physical (E : CauchyLensEndpointAssemblyData) {ε τ h : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (hh : 0 < h)
    (i : CauchyLensEndpointPiece) (f : CauchyArcL2) :
    (E.diagonal ε τ h i f : ℝ → ℂ) =ᵐ[volume]
      (E.support i).indicator (fun s => ∫ t in E.support i,
        cauchyArcPhysicalNormalKernel (E.point i) (E.velocity i) (ε : ℂ) ((ε*τ)*h) s t * f t) := by
  have hs : ε*τ = 1 ∨ ε*τ = -1 := by
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  rcases i with i | (_ | j)
  · exact cauchyArcNormalOp_physical (E.cellShort i) hh _ _ hs f
  · have ho : E.o ≠ 0 := norm_ne_zero_iff.mp (by rw [E.o_unit]; norm_num)
    exact (cauchyRayOrientedDiagonalPadded_physical ho (cauchyCircleOutRay_sub E.chart.tip E.o E.ρ) hh hε hτ f).2
  · exact cauchyArcNormalOp_physical ((E.collar j).shortData (E.short j)) hh _ _ hs f

/-- Genuine finite Hilbert assembly (PiLp with exponent two), with one
physical normalized block for all ordered pairs. Off-diagonal entries
are identical across the two sides. The jump is exactly the sum of the
support projections, not identity on the artificially padded line. -/
theorem assemble (E : CauchyLensEndpointAssemblyData) (ε : CauchyLensEndpointPiece → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ B : ℝ → CauchyPaddedBlocks CauchyLensEndpointPiece,
      (∀ i τ, B τ i i = E.diagonal (ε i) τ 0 i) ∧
      (∀ i j, i ≠ j → ∀ τ, B τ i j = B 0 i j) ∧
      (∀ i j, i ≠ j → CauchyEndpointBlockRep (E.support i) (E.support j)
        (E.point i) (E.point j) (E.velocity j) (ε j : ℂ) (B 0 i j)) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (B τ)‖ ≤ 27^2*E.cap) ∧
      cauchyContourAssemble (B 1) - cauchyContourAssemble (B (-1)) =
        cauchyContourDiag E.projection := by
  classical
  have ho (i j : CauchyLensEndpointPiece) (h : i ≠ j) :
      ∃ T : CauchyArcOp, ‖T‖ ≤ E.cap ∧ CauchyEndpointBlockRep (E.support i) (E.support j)
        (E.point i) (E.point j) (E.velocity j) (ε j : ℂ) T := by
    apply E.offdiag h
    rcases hε j with h' | h' <;> simp only [h',Complex.ofReal_one,Complex.ofReal_neg,norm_neg,norm_one]
  let B (τ : ℝ) (i j : CauchyLensEndpointPiece) : CauchyArcOp :=
    if h : i = j then E.diagonal (ε i) τ 0 i else (ho i j h).choose
  have hd (i : CauchyLensEndpointPiece) (τ : ℝ) : B τ i i = E.diagonal (ε i) τ 0 i := by
    unfold B
    rw [dite_eq_left rfl]
  have hf (i j : CauchyLensEndpointPiece) (hij : i ≠ j) (τ : ℝ) : B τ i j = (ho i j hij).choose := by
    unfold B
    rw [dite_eq_right hij]
  refine ⟨B,hd,fun i j hij τ => (hf i j hij τ).trans (hf i j hij 0).symm,?_,?_,?_⟩
  · intro i j hij
    rw [hf i j hij 0]
    exact (ho i j hij).choose_spec.2
  · intro τ hτ
    have hb (i j : CauchyLensEndpointPiece) : ‖B τ i j‖ ≤ E.cap := by
      by_cases hij : i = j
      · subst j
        rw [hd]
        exact E.diagonal_norm_le (hε i) hτ _ i
      · rw [hf i j hij τ]
        exact (ho i j hij).choose_spec.1
    have H := cauchyContourAssemble_norm_le_card_sq (B τ) hb
    rwa [cauchyLensEndpointPiece_card] at H
  · apply cauchyContourAssemble_jump
    · intro i
      rw [hd,hd]
      exact E.diagonal_jump (hε i) i
    · intro i j hij
      exact (hf i j hij 1).trans (hf i j hij (-1)).symm

end CauchyLensEndpointAssemblyData

end Nuttall.DeficitI
