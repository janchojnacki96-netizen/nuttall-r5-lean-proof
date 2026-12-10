import Nuttall.DeficitICauchyLensCirclePartition

/-!
# Physical local Cauchy blocks at a lens endpoint

The finite collar pieces are actual inverse-chart Airy rays in true
arclength, not rays in the chart measured with the wrong measure.
A reversal at a circular cell's end is a change of variables, not a
change in physical source orientation. All bounded blocks here are
between physical pieces of one endpoint before the lens transition;
no cross-endpoint or middle-lens topology is presumed.
-/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace Nuttall.DeficitI

/-- Uniform local chart inputs at one physical tip. -/
structure CauchyLensEndpointChart where
  Z : ℂ → ℂ
  W : ℂ → ℂ
  tip : ℂ
  linear : ℂ
  R : ℝ
  R_nonneg : 0 ≤ R
  linear_ne_zero : linear ≠ 0
  anchor : Z 0 = tip
  deriv : ∀ w ∈ closedBall (0:ℂ) R, HasDerivAt Z (W w) w
  close : ∀ w ∈ closedBall (0:ℂ) R, ‖W w-linear‖ ≤ ‖linear‖/8

def CauchyLensEndpointChart.point (C : CauchyLensEndpointChart) (j : Bool) (x : ℝ) : ℂ :=
  C.Z (cauchyAiryLensDirection j*(x : ℂ))

def CauchyLensEndpointChart.velocity (C : CauchyLensEndpointChart) (j : Bool) (x : ℝ) : ℂ :=
  C.W (cauchyAiryLensDirection j*(x : ℂ))*cauchyAiryLensDirection j

theorem CauchyLensEndpointChart.rayData (C : CauchyLensEndpointChart) (j : Bool) :
    CauchyLensRayData (C.point j) (C.velocity j) C.tip (C.linear*cauchyAiryLensDirection j) C.R :=
  cauchyLensRayData_of_chart C.R_nonneg C.linear_ne_zero (cauchyAiryLensDirection_unit j)
    C.anchor C.deriv C.close

/-- A physical collar segment, starting at its actual circle exit. The
curvature input is in the inverse chart, before arclength normalization. -/
structure CauchyLensEndpointCollar (C : CauchyLensEndpointChart) (ρ : ℝ) where
  side : Bool
  start : ℝ
  stop : ℝ
  lo : ℝ
  hi : ℝ
  acceleration : ℝ → ℂ
  accelBound : ℝ
  start_mem : start ∈ Icc 0 C.R
  stop_mem : stop ∈ Icc 0 C.R
  start_pos : 0 < start
  circle_exit : ‖C.point side start-C.tip‖ = ρ
  regular : CauchyRegularCurveData (C.point side) (C.velocity side) acceleration lo start stop hi
    ((7/8 : ℝ)*‖C.linear‖) accelBound ((9/8 : ℝ)*‖C.linear‖)

namespace CauchyLensEndpointCollar

variable {C : CauchyLensEndpointChart} {ρ : ℝ}

def len (A : CauchyLensEndpointCollar C ρ) : ℝ :=
  cauchyCurveArclength (C.velocity A.side) A.start A.stop

def point (A : CauchyLensEndpointCollar C ρ) : ℝ → ℂ :=
  cauchyCurveArclengthParam (C.point A.side) (C.velocity A.side) A.start A.lo A.hi

def velocity (A : CauchyLensEndpointCollar C ρ) : ℝ → ℂ :=
  cauchyCurveArclengthTangent (C.velocity A.side) A.start A.lo A.hi

def curveIndex (A : CauchyLensEndpointCollar C ρ) (s : ℝ) : ℝ :=
  cauchyCurveArclengthInv (C.velocity A.side) A.start A.lo A.hi s

def κ (A : CauchyLensEndpointCollar C ρ) : ℝ :=
  2*A.accelBound/((7/8 : ℝ)*‖C.linear‖)^2

theorem curveData (A : CauchyLensEndpointCollar C ρ) :
    CauchyBoundedCurvatureArcData A.point A.velocity A.κ A.len :=
  A.regular.arclengthParam

theorem finiteData (A : CauchyLensEndpointCollar C ρ) :
    CauchyFiniteArcData A.point A.velocity A.len :=
  A.curveData.toFiniteArcData

theorem arclength_cover (A : CauchyLensEndpointCollar C ρ) :
    A.point '' Icc 0 A.len = C.point A.side '' Icc A.start A.stop :=
  A.regular.arclengthParam_image

theorem point_zero (A : CauchyLensEndpointCollar C ρ) :
    A.point 0 = C.point A.side A.start :=
  A.regular.arclengthParam_endpoints.1

theorem point_index (A : CauchyLensEndpointCollar C ρ) (s : ℝ) :
    A.point s = C.point A.side (A.curveIndex s) := rfl

theorem curveIndex_mem (A : CauchyLensEndpointCollar C ρ) {s : ℝ} (hs : s ∈ Icc 0 A.len) :
    A.curveIndex s ∈ Icc A.start A.stop :=
  A.regular.inverse_mem hs

theorem curveIndex_local (A : CauchyLensEndpointCollar C ρ) {s : ℝ} (hs : s ∈ Icc 0 A.len) :
    A.curveIndex s ∈ Icc 0 C.R :=
  ⟨A.start_mem.1.trans (A.curveIndex_mem hs).1,(A.curveIndex_mem hs).2.trans A.stop_mem.2⟩

theorem len_le_at_index (A : CauchyLensEndpointCollar C ρ) {s : ℝ} (hs : s ∈ Icc 0 A.len) :
    s ≤ (9/8 : ℝ)*‖C.linear‖*(A.curveIndex s-A.start) := by
  let y := A.curveIndex s
  have hy : y ∈ Icc A.start A.stop := A.curveIndex_mem hs
  have D := A.regular
  have Dy : CauchyRegularCurveData (C.point A.side) (C.velocity A.side) A.acceleration
      A.lo A.start y A.hi ((7/8 : ℝ)*‖C.linear‖) A.accelBound ((9/8 : ℝ)*‖C.linear‖) :=
    ⟨D.left_open,hy.1,hy.2.trans_lt D.right_open,D.curve_deriv,D.velocity_deriv,D.regular,
      D.speed_pos,
      fun u hu => D.speed_lower u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => D.speed_upper u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => D.acceleration_upper u ⟨hu.1,hu.2.trans hy.2⟩⟩
  have H := D.arclength_inverse hs
  change cauchyCurveArclength (C.velocity A.side) A.start y = s at H
  calc
    s = cauchyCurveArclength (C.velocity A.side) A.start y := H.symm
    _ ≤ _ := Dy.length_bounds.2

theorem shortData (A : CauchyLensEndpointCollar C ρ) (hshort : A.κ * A.len ≤ 1) :
    CauchyArcData A.point A.velocity A.κ A.len :=
  ⟨A.curveData.curvature_nonneg,A.finiteData.length_nonneg,hshort,A.finiteData.tangent,
    A.curveData.tangentDeriv,A.finiteData.tangent_unit⟩

end CauchyLensEndpointCollar

/-- Verbatim normalized row representation, including both support
restrictions in the common padded L² coordinates. -/
def CauchyEndpointBlockRep (S R : Set ℝ) (γ η w : ℝ → ℂ) (σ : ℂ) (T : CauchyArcOp) : Prop :=
  ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume] cauchySeparatedPhysicalApply S R γ η w σ f

private theorem cauchyEndpointRep_congr {S R S' R' : Set ℝ}
    (hS : S =ᵐ[(volume : Measure ℝ)] S') (hR : R =ᵐ[(volume : Measure ℝ)] R')
    {γ η w : ℝ → ℂ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep S R γ η w σ T) : CauchyEndpointBlockRep S' R' γ η w σ T := by
  intro f
  refine (hT f).trans ?_
  unfold cauchySeparatedPhysicalApply
  have E : (fun s : ℝ => ∫ t in R, (cauchyArcCauchyScale σ * (w t/(η t-γ s))) * f t) =
      fun s => ∫ t in R', (cauchyArcCauchyScale σ * (w t/(η t-γ s))) * f t := by
    funext s
    exact setIntegral_congr_set hR
  rw [E]
  exact indicator_ae_eq_of_ae_eq_set hS

/-- The identity/reversal options frequently needed at a circle vertex. -/
def cauchyEndpointFlip (L : ℝ) (r : Bool) (s : ℝ) : ℝ := if r then L-s else s

private theorem cauchyEndpointFlip_measurePreserving (L : ℝ) (r : Bool) :
    MeasurePreserving (cauchyEndpointFlip L r) volume volume := by
  cases r
  · exact MeasurePreserving.id volume
  · exact cauchyArcReverse_measurePreserving L

private theorem cauchyEndpointFlip_embedding (L : ℝ) (r : Bool) :
    MeasurableEmbedding (cauchyEndpointFlip L r) := by
  cases r
  · exact MeasurableEmbedding.id
  · exact measurableEmbedding_subLeft L

private theorem cauchyEndpointFlip_preimage (L : ℝ) (r : Bool) :
    cauchyEndpointFlip L r ⁻¹' Icc 0 L = Icc 0 L := by
  cases r
  · rfl
  · exact cauchyArcReverse_preimage_Icc L

private theorem cauchyEndpointFlip_involutive (L : ℝ) (r : Bool) (s : ℝ) :
    cauchyEndpointFlip L r (cauchyEndpointFlip L r s) = s := by
  cases r <;> simp [cauchyEndpointFlip]

private def cauchyEndpointFlipIso (L : ℝ) (r : Bool) : CauchyArcL2 →ₗᵢ[ℂ] CauchyArcL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (cauchyEndpointFlip L r) (cauchyEndpointFlip_measurePreserving L r)

private theorem cauchyEndpointFlipIso_ae (L : ℝ) (r : Bool) (f : CauchyArcL2) :
    (cauchyEndpointFlipIso L r f : ℝ → ℂ) =ᵐ[volume] f ∘ cauchyEndpointFlip L r :=
  Lp.coeFn_compMeasurePreserving f (cauchyEndpointFlip_measurePreserving L r)

def cauchyEndpointFlipBlock (L M : ℝ) (r q : Bool) (T : CauchyArcOp) : CauchyArcOp :=
  (cauchyEndpointFlipIso L r).toContinuousLinearMap.comp
    (T.comp (cauchyEndpointFlipIso M q).toContinuousLinearMap)

theorem cauchyEndpointFlipBlock_norm (L M : ℝ) (r q : Bool) (T : CauchyArcOp) :
    ‖cauchyEndpointFlipBlock L M r q T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖cauchyEndpointFlipIso L r (T (cauchyEndpointFlipIso M q f))‖ ≤ ‖T‖*‖f‖
  rw [LinearIsometry.norm_map,← (cauchyEndpointFlipIso M q).norm_map f]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Restore canonical coordinates after either finite arc is reversed
away from the touching vertex. The source velocity is pulled back, not
differentiated again, thus preserving orientation. -/
theorem cauchyEndpointFlipBlock_physical (L M : ℝ) (r q : Bool)
    {γ η w : ℝ → ℂ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M)
      (γ ∘ cauchyEndpointFlip L r) (η ∘ cauchyEndpointFlip M q) (w ∘ cauchyEndpointFlip M q) σ T) :
    CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w σ (cauchyEndpointFlipBlock L M r q T) := by
  intro f
  let X := cauchyEndpointFlip L r
  let Y := cauchyEndpointFlip M q
  let f' := cauchyEndpointFlipIso M q f
  let K (s t : ℝ) := cauchyArcCauchyScale σ * (w t/(η t-γ s))
  have H := (cauchyEndpointFlip_measurePreserving L r).quasiMeasurePreserving.ae_eq_comp (hT f')
  filter_upwards [cauchyEndpointFlipIso_ae L r (T f'),H] with s hS hT'
  change cauchyEndpointFlipIso L r (T f') s = cauchySeparatedPhysicalApply (Icc 0 L) (Icc 0 M) γ η w σ f s
  change T f' (X s) = (Icc 0 L).indicator (fun z => ∫ t in Icc 0 M, K (X z) (Y t)*f' t) (X s) at hT'
  rw [hS]
  change T f' (X s) = _
  rw [hT',cauchySeparatedPhysicalApply]
  have hxs : X s ∈ Icc 0 L ↔ s ∈ Icc 0 L := by
    change s ∈ X ⁻¹' Icc 0 L ↔ _
    rw [cauchyEndpointFlip_preimage L r]
  by_cases hs : s ∈ Icc 0 L
  · rw [indicator_of_mem hs,indicator_of_mem (hxs.2 hs),
      show X (X s) = s from cauchyEndpointFlip_involutive L r s]
    change (∫ t in Icc 0 M, K s (Y t)*f' t) = ∫ t in Icc 0 M, K s t*f t
    have hg : (f' : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 M)] f ∘ Y :=
      (cauchyEndpointFlipIso_ae M q f).filter_mono (ae_mono Measure.restrict_le_self)
    calc
      _ = ∫ t in Icc 0 M, K s (Y t)*f (Y t) :=
        integral_congr_ae (hg.mono fun t ht => congrArg (fun x : ℂ => K s (Y t)*x) ht)
      _ = _ := by
        have hI := ((cauchyEndpointFlip_measurePreserving M q).restrict_preimage
          (measurableSet_Icc (a := (0 : ℝ)) (b := M))).integral_comp (cauchyEndpointFlip_embedding M q)
          (fun t => K s (Y t)*f (Y t))
        simpa only [Y,cauchyEndpointFlip_preimage,cauchyEndpointFlip_involutive] using hI.symm
  · rw [indicator_of_notMem hs,indicator_of_notMem (fun h => hs (hxs.1 h))]

/-- Uniform Schur block between any two touching finite arcs with the
checked physical gap. Choose the away-parameters independently. -/
theorem cauchyEndpointTouchingArcs {γ η v w : ℝ → ℂ} {L M c : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (r q : Bool) {σ : ℂ} (hσ : ‖σ‖ = 1) (hc : 0 < c)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, c*(s+t) ≤
      ‖γ (cauchyEndpointFlip L r s)-η (cauchyEndpointFlip M q t)‖) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w σ T := by
  let X := cauchyEndpointFlip L r
  let Y := cauchyEndpointFlip M q
  have hX : MapsTo X (Ioc 0 L) (Icc 0 L) := by
    intro s hs
    change s ∈ X ⁻¹' Icc 0 L
    rw [cauchyEndpointFlip_preimage L r]
    exact ⟨hs.1.le,hs.2⟩
  have hY : MapsTo Y (Ioc 0 M) (Icc 0 M) := by
    intro t ht
    change t ∈ Y ⁻¹' Icc 0 M
    rw [cauchyEndpointFlip_preimage M q]
    exact ⟨ht.1.le,ht.2⟩
  have hXc : Continuous X := by cases r <;> unfold X cauchyEndpointFlip <;> simp only [eq_self,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  have hYc : Continuous Y := by cases q <;> unfold Y cauchyEndpointFlip <;> simp only [eq_self,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  obtain ⟨T,hn,hT⟩ := d8CR_touching_operator measurableSet_Ioc measurableSet_Ioc
    (fun s hs => hs.1) (fun t ht => ht.1) (A.continuousOn.comp hXc.continuousOn hX)
    (B.continuousOn.comp hYc.continuousOn hY) (B.tangent_continuous.comp hYc.continuousOn hY)
    (fun t ht => B.tangent_unit _ (hY ht)) hσ hc
    (fun s hs t ht => hsep s ⟨hs.1.le,hs.2⟩ t ⟨ht.1.le,ht.2⟩)
  exact ⟨cauchyEndpointFlipBlock L M r q T,(cauchyEndpointFlipBlock_norm ..).trans hn,
    cauchyEndpointFlipBlock_physical L M r q (cauchyEndpointRep_congr Ioc_ae_eq_Icc Ioc_ae_eq_Icc hT)⟩

/-- Two-direction construction between separated compact arcs. -/
theorem cauchyEndpointSeparatedArcs_both {γ η v w : ℝ → ℂ} {L M δ : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) (hδ : 0 < δ)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, δ ≤ ‖γ s-η t‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ √(L*M)/(2*Real.pi*δ) ∧ ‖U‖ ≤ √(L*M)/(2*Real.pi*δ) ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w σ T ∧
      CauchyEndpointBlockRep (Icc 0 M) (Icc 0 L) η γ v τ U := by
  obtain ⟨T,ht,hT⟩ := cauchySeparated_finite_arcs hσ A B hδ fun s hs t hT => by
    rw [norm_sub_rev]
    exact hsep s hs t hT
  obtain ⟨U,hu,hU⟩ := cauchySeparated_finite_arcs hτ B A hδ fun t ht s hS => hsep s hS t ht
  rw [mul_comm M L] at hu
  exact ⟨T,U,ht,hu,hT,hU⟩

private theorem cauchyEndpoint_circle_angle_mem {α β ρ : ℝ} (hρ : 0 < ρ)
    (j : Fin 24) {s : ℝ} (hs : s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β j)) :
    cauchyLensCircleCut α β j.val+s/ρ ∈ Icc (cauchyLensCircleCut α β j.val)
      (cauchyLensCircleCut α β (j.val+1)) := by
  rw [cauchyLensCircleCut_step]
  exact ⟨le_add_of_nonneg_right (div_nonneg hs.1 hρ.le),
    add_le_add (le_refl _) ((div_le_iff₀ hρ).2 (by simpa only [cauchyLensCircleCellLen,mul_comm] using hs.2))⟩

/-- Attached circle/Airy collar pair in both physical row orders. The
circle side may be either of the two adjoining partition cells. -/
theorem cauchyEndpointCircleCollar_touching {C : CauchyLensEndpointChart} {ρ α β : ℝ}
    (A : CauchyLensEndpointCollar C ρ) (K : CauchyLensCircleAngles α β)
    (hρ : 0 < ρ) {o : ℂ} (ho : ‖o‖ = 1) (j : Fin 24) (r : Bool)
    (hjoin : C.point A.side A.start =
      cauchyCirclePoint C.tip o ρ (cauchyLensCircleCut α β (if r then j.val+1 else j.val)))
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 9/2 ∧ ‖U‖ ≤ 9/2 ∧
      CauchyEndpointBlockRep (Icc 0 (cauchyLensCircleCellLen ρ α β j)) (Icc 0 A.len)
        (cauchyLensCircleCellPatch C.tip o ρ α β j) A.point A.velocity σ T ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 (cauchyLensCircleCellLen ρ α β j))
        A.point (cauchyLensCircleCellPatch C.tip o ρ α β j)
        (cauchyCirclePatchVel (cauchyLensCircleCellRadial o α β j) ρ 1) τ U := by
  let L := cauchyLensCircleCellLen ρ α β j
  let γ := cauchyLensCircleCellPatch C.tip o ρ α β j
  let v := cauchyCirclePatchVel (cauchyLensCircleCellRadial o α β j) ρ 1
  have B : CauchyFiniteArcData γ v L := (K.cell_shortArc hρ ho j).toFiniteArcData
  have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 A.len) :
      (1/9 : ℝ)*(s+t) ≤ ‖γ (cauchyEndpointFlip L r s)-A.point t‖ := by
    have H := K.lens_cell_touching ho hρ (C.rayData A.side) A.start_mem A.start_pos
      (A.curveIndex_local ht) (A.curveIndex_mem ht).1 j r hjoin hs
      (show t ≤ (9/8 : ℝ)*‖C.linear*cauchyAiryLensDirection A.side‖*(A.curveIndex t-A.start) by
        simpa only [norm_mul,cauchyAiryLensDirection_unit,mul_one] using A.len_le_at_index ht)
    rw [← A.point_index] at H
    simpa only [norm_sub_rev,one_div,mul_comm,div_eq_mul_inv,one_mul,γ,cauchyEndpointFlip,L] using H
  obtain ⟨T,hT,hTR⟩ := cauchyEndpointTouchingArcs B A.finiteData r false hσ (by norm_num : (0:ℝ) < 1/9)
    (fun s hs t ht => hsep s hs t ht)
  obtain ⟨U,hU,hUR⟩ := cauchyEndpointTouchingArcs A.finiteData B false r hτ (by norm_num : (0:ℝ) < 1/9)
    (fun t ht s hs => by
      change (1/9 : ℝ)*(t+s) ≤ ‖A.point t-γ (cauchyEndpointFlip L r s)‖
      rw [norm_sub_rev,add_comm]
      exact hsep s hs t ht)
  norm_num at hT hU
  exact ⟨T,U,hT,hU,hTR,hUR⟩

/-- Disjoint circle/Airy collar blocks in both orders, with actual
arclength and separation ρ/104. -/
theorem cauchyEndpointCircleCollar_separated {C : CauchyLensEndpointChart} {ρ α β : ℝ}
    (A : CauchyLensEndpointCollar C ρ) (K : CauchyLensCircleAngles α β)
    (hρ : 0 < ρ) {o : ℂ} (ho : ‖o‖ = 1) {k : ℕ} (hk : k = 0 ∨ k = 8 ∨ k = 16)
    (hjoin : C.point A.side A.start = cauchyCirclePoint C.tip o ρ (cauchyLensCircleCut α β k))
    (j : Fin 24) (hj : j.val+1 ≠ k ∧ j.val ≠ k ∧ (k = 0 → j.val+1 ≠ 24))
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp,
      ‖T‖ ≤ √(cauchyLensCircleCellLen ρ α β j*A.len)/(2*Real.pi*(ρ/104)) ∧
      ‖U‖ ≤ √(cauchyLensCircleCellLen ρ α β j*A.len)/(2*Real.pi*(ρ/104)) ∧
      CauchyEndpointBlockRep (Icc 0 (cauchyLensCircleCellLen ρ α β j)) (Icc 0 A.len)
        (cauchyLensCircleCellPatch C.tip o ρ α β j) A.point A.velocity σ T ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 (cauchyLensCircleCellLen ρ α β j))
        A.point (cauchyLensCircleCellPatch C.tip o ρ α β j)
        (cauchyCirclePatchVel (cauchyLensCircleCellRadial o α β j) ρ 1) τ U := by
  apply cauchyEndpointSeparatedArcs_both (K.cell_shortArc hρ ho j).toFiniteArcData A.finiteData hσ hτ
    (by positivity)
  intro s hs t ht
  rw [cauchyLensCircleCellPatch_angular,norm_sub_rev,A.point_index]
  exact K.lens_cell_separated ho hρ (C.rayData A.side) A.start_mem A.start_pos
    (A.curveIndex_local ht) (A.curveIndex_mem ht).1 hk hjoin j hj (cauchyEndpoint_circle_angle_mem hρ j hs)

private theorem cauchyEndpointOutRay_affine (z o : ℂ) (ρ : ℝ) :
    cauchyCircleOutRay z o ρ = cauchySeparatedLine (z+o*(ρ : ℂ)) o := by
  funext t
  unfold cauchyCircleOutRay cauchySeparatedLine
  push_cast
  ring

/-- Infinite vertical ray against a true finite lens collar: both
orders are actual rows and satisfy the mixed affine bound. -/
theorem cauchyEndpointVerticalCollar_separated {C : CauchyLensEndpointChart} {ρ : ℝ}
    (A : CauchyLensEndpointCollar C ρ) (hρ : 0 < ρ) {o : ℂ} (ho : ‖o‖ = 1)
    (haxis : 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent C.linear) o)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ √(8*A.len/ρ)/(2*Real.pi) ∧ ‖U‖ ≤ √(8*A.len/ρ)/(2*Real.pi) ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Ioi 0) A.point (cauchyCircleOutRay C.tip o ρ)
        (fun _ => o) σ T ∧
      CauchyEndpointBlockRep (Ioi 0) (Icc 0 A.len) (cauchyCircleOutRay C.tip o ρ)
        A.point A.velocity τ U := by
  have hsep (s : ℝ) (hs : s ∈ Icc 0 A.len) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ρ/2 ≤ ‖cauchySeparatedLine (C.tip+o*(ρ : ℂ)) o t-A.point s‖ := by
    rw [← cauchyEndpointOutRay_affine, A.point_index]
    have H := cauchyAiryLens_verticalRay_gap C.R_nonneg C.linear_ne_zero C.anchor C.deriv C.close
      haxis hρ.le (A.curveIndex_local hs) (show (0:ℝ) < t from ht).le A.side
    have hnon : 0 ≤ (3/8 : ℝ)*‖C.linear‖*A.curveIndex s := by positivity [(A.curveIndex_local hs).1]
    have Ht : 0 ≤ t := (show (0:ℝ) < t from ht).le
    unfold CauchyLensEndpointChart.point
    linarith only [H,hnon,Ht]
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchySeparated_finite_line_both A.finiteData
    (by positivity : 0 < ρ/2) measurableSet_Ioi ho hσ hτ hsep
  have he : 4*A.len/(ρ/2) = 8*A.len/ρ := by field_simp [hρ.ne']; ring
  rw [he] at hT hU
  rw [← cauchyEndpointOutRay_affine] at hTR hUR
  exact ⟨T,U,hT,hU,hTR,hUR⟩

/-- Both distinct Airy collars retain a ρ/2 gap under the actual
arclength reparametrizations, not just at their initial nodes. -/
theorem cauchyEndpointCollars_gap {C : CauchyLensEndpointChart} {ρ : ℝ}
    (A B : CauchyLensEndpointCollar C ρ) (hside : A.side ≠ B.side) (hρ : 0 < ρ)
    {s t : ℝ} (hs : s ∈ Icc 0 A.len) (ht : t ∈ Icc 0 B.len) :
    ρ/2 ≤ ‖A.point s-B.point t‖ := by
  have hl (D : CauchyLensEndpointCollar C ρ) {x : ℝ} (hx : x ∈ Icc 0 D.len) :
      ρ ≤ (9/8 : ℝ)*‖C.linear‖*D.curveIndex x := by
    have ray := C.rayData D.side
    have hq : ρ ≤ ‖C.point D.side (D.curveIndex x)-C.tip‖ := by
      exact D.circle_exit.symm.trans_le
        (ray.radius_strictMono.monotoneOn D.start_mem (D.curveIndex_local hx) (D.curveIndex_mem hx).1)
    exact hq.trans (by
      simpa only [norm_mul,cauchyAiryLensDirection_unit,mul_one] using
        (ray.radius_bounds (D.curveIndex_local hx)).2)
  have h₁ := hl A hs
  have h₂ := hl B ht
  have hD : (‖C.linear‖/2)*(A.curveIndex s+B.curveIndex t) ≤ ‖A.point s-B.point t‖ := by
    have H (r t : ℝ) (hr : r ∈ Icc 0 C.R) (ht : t ∈ Icc 0 C.R) :=
      cauchyAiryLensRays_physical_separation C.R_nonneg C.linear_ne_zero C.anchor C.deriv C.close hr ht
    rw [A.point_index,B.point_index,CauchyLensEndpointChart.point,CauchyLensEndpointChart.point]
    cases hA : A.side <;> cases hB : B.side
    · exact (hside (hA.trans hB.symm)).elim
    · rw [norm_sub_rev,add_comm]
      exact H _ _ (B.curveIndex_local ht) (A.curveIndex_local hs)
    · exact H _ _ (A.curveIndex_local hs) (B.curveIndex_local ht)
    · exact (hside (hA.trans hB.symm)).elim
  exact (by nlinarith only [h₁,h₂,hρ] : ρ/2 ≤ (‖C.linear‖/2)*(A.curveIndex s+B.curveIndex t)).trans hD

/-- Exact Cauchy blocks between distinct physical Airy collars. -/
theorem cauchyEndpointCollars_separated {C : CauchyLensEndpointChart} {ρ : ℝ}
    (A B : CauchyLensEndpointCollar C ρ) (hside : A.side ≠ B.side) (hρ : 0 < ρ)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ √(A.len*B.len)/(2*Real.pi*(ρ/2)) ∧
      ‖U‖ ≤ √(A.len*B.len)/(2*Real.pi*(ρ/2)) ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 B.len) A.point B.point B.velocity σ T ∧
      CauchyEndpointBlockRep (Icc 0 B.len) (Icc 0 A.len) B.point A.point A.velocity τ U :=
  cauchyEndpointSeparatedArcs_both A.finiteData B.finiteData hσ hτ (by positivity)
    (fun _ hs _ ht => cauchyEndpointCollars_gap A B hside hρ hs ht)

end Nuttall.DeficitI
