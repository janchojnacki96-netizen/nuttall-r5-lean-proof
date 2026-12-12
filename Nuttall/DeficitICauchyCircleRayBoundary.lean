import Nuttall.DeficitICauchyCircleRayBlock

/-!
# Physical off-diagonal approach to the circle/ray boundary matrix

At interior target points, the other pieces have a positive row-dependent
gap. The row on an infinite affine source still has square-integrable
kernel by its inverse-square tail; no product-square bound for two infinite
rays is asserted. The physical off-diagonal row actually converges from any
approach to that target point, independently of the direction of approach.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Nuttall.DeficitI

/-- An absolutely integrable Cauchy row with a fixed source gap is stable
under any target displacement at most half that gap. -/
theorem cauchyLocalPhysicalRow_continuous {R : Set ℝ} {η w : ℝ → ℂ}
    (hη : Measurable η) (hw : Measurable w) (σ : ℂ) (f : CauchyArcL2)
    {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂(volume : Measure ℝ).restrict R, δ ≤ ‖η t - x‖)
    (hbase : IntegrableOn (fun t =>
      (cauchyArcCauchyScale σ * (w t / (η t - x))) * f t) R volume) :
    (∀ z : ℂ, ‖z-x‖ ≤ δ/2 → IntegrableOn (fun t =>
      (cauchyArcCauchyScale σ * (w t / (η t-z))) * f t) R volume) ∧
    ContinuousAt (fun z : ℂ => ∫ t in R,
      (cauchyArcCauchyScale σ * (w t / (η t-z))) * f t) x := by
  let μ := (volume : Measure ℝ).restrict R
  let F (z : ℂ) (t : ℝ) : ℂ := (cauchyArcCauchyScale σ * (w t / (η t-z))) * f t
  have hm (z : ℂ) : Measurable (F z) :=
    (measurable_const.mul (hw.div (hη.sub measurable_const))).mul
      (Lp.stronglyMeasurable f).measurable
  have hM : Integrable (fun t => 2 * ‖F x t‖) μ := hbase.norm.const_mul 2
  have hb (z : ℂ) (hz : ‖z-x‖ ≤ δ/2) : ∀ᵐ t ∂μ, ‖F z t‖ ≤ 2 * ‖F x t‖ := by
    filter_upwards [hgap] with t ht
    have H := norm_sub_le (η t-z) (x-z)
    rw [sub_sub_sub_cancel_right, norm_sub_rev x z] at H
    have H' : ‖η t-x‖/2 ≤ ‖η t-z‖ := by linarith only [H,hz,ht]
    have hi := inv_anti₀ (by linarith only [hδ,ht] : 0 < ‖η t-x‖/2) H'
    have hI : ‖η t-z‖⁻¹ ≤ 2 * ‖η t-x‖⁻¹ := by
      convert hi using 1
      rw [div_eq_mul_inv, mul_inv]
      norm_num [mul_comm]
    have HM := mul_le_mul_of_nonneg_left hI
      (by positivity : 0 ≤ ‖cauchyArcCauchyScale σ‖ * ‖w t‖ * ‖f t‖)
    simpa only [F,norm_mul,norm_div,div_eq_mul_inv,norm_inv] using
      (calc
        ‖cauchyArcCauchyScale σ‖ * (‖w t‖ * ‖η t-z‖⁻¹) * ‖f t‖ =
            (‖cauchyArcCauchyScale σ‖ * ‖w t‖ * ‖f t‖) * ‖η t-z‖⁻¹ := by ring
        _ ≤ _ := HM
        _ = 2 * (‖cauchyArcCauchyScale σ‖ * (‖w t‖ * ‖η t-x‖⁻¹) * ‖f t‖) := by ring)
  refine ⟨fun z hz => hM.mono' (hm z).aestronglyMeasurable (hb z hz),?_⟩
  have he : ∀ᶠ z : ℂ in 𝓝 x, ‖z-x‖ ≤ δ/2 := by
    apply (Metric.eventually_nhds_iff.2 ⟨δ/2, by positivity, fun _ hz => hz⟩).mono
    intro z hz
    exact (show ‖z-x‖ < δ/2 by simpa only [dist_eq_norm] using hz).le
  change Tendsto (fun z => ∫ t, F z t ∂μ) (𝓝 x) (𝓝 (∫ t, F x t ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖F x t‖)
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) (he.mono hb) hM
  filter_upwards [hgap] with t ht
  have hne : η t-x ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at ht
    exact (lt_irrefl 0) (hδ.trans_le ht)
  exact (continuousAt_const.mul (continuousAt_const.div
    (continuousAt_const.sub continuousAt_id) hne)).mul continuousAt_const

private theorem cauchyAffineRow_inverse_memLp
    (o d x : ℂ) (hd : ‖d‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      δ ≤ ‖cauchySeparatedLine o d t-x‖) :
    MemLp (fun t => (cauchySeparatedLine o d t-x)⁻¹) 2
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
  let D (t : ℝ) := cauchySeparatedLine o d t-x
  have hD : Measurable D := by unfold D cauchySeparatedLine; fun_prop
  apply (memLp_two_iff_integrable_sq_norm hD.inv.aestronglyMeasurable).2
  let A := 2*(‖o-x‖+1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hpart : Ioc 0 A ∪ Ioi A = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨ht,_⟩ | ht)
      · exact ht
      · exact hA.trans ht
    · intro ht
      by_cases h : t ≤ A
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
  change IntegrableOn (fun t => ‖(D t)⁻¹‖^2) (Ioi 0) volume
  rw [← hpart,integrableOn_union]
  constructor
  · have hδInt : IntegrableOn (fun _ : ℝ => δ⁻¹^2) (Ioc 0 A) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine hδInt.mono' (hD.inv.norm.pow_const 2).aestronglyMeasurable ?_
    have hgap' := hgap.filter_mono
      (ae_mono (Measure.restrict_mono (s := Ioc 0 A) (s' := Ioi 0)
        (fun _ h => h.1) (le_refl (volume : Measure ℝ))))
    filter_upwards [hgap'] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_inv]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hδ ht) 2
  · have hTail : IntegrableOn (fun t : ℝ => 4 * t ^ (-2 : ℝ)) (Ioi A) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hA).const_mul 4
    refine hTail.mono' (hD.inv.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := A))] with t ht
    have hyt : 0 < t := hA.trans ht
    have hJ : ‖(t : ℂ)*d‖ = t := by simp [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hyt]
    have htri := norm_sub_le (D t) (o-x)
    have hsum : D t-(o-x) = (t : ℂ)*d := by dsimp [D,cauchySeparatedLine]; ring
    rw [hsum,hJ] at htri
    have hDlo : t/2 ≤ ‖D t‖ := by
      change 2*(‖o-x‖+1) < t at ht
      linarith only [ht,htri]
    have hi := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg (D t)))
      (inv_anti₀ (by positivity : 0 < t/2) hDlo) 2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_inv]
    refine hi.trans_eq ?_
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,Real.rpow_neg hyt.le,Real.rpow_two]
    field_simp
    ring

/-- Vertices are omitted only from pointwise statements, not from support
of the L² data. -/
abbrev d8CRInterior (ρ : ℝ) : CauchyD8CircleRayPiece → Set ℝ
  | .inl _ => Ioo 0 (d8OctantWidth ρ)
  | .inr _ => Ioi 0

theorem d8CRInterior_subset (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    d8CRInterior ρ i ⊆ d8CRSupport ρ i := by
  cases i
  · exact Ioo_subset_Icc_self
  · exact Subset.rfl

theorem d8CRInterior_ae (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    (volume : Measure ℝ).restrict (d8CRInterior ρ i) = volume.restrict (d8CRSupport ρ i) := by
  cases i
  · exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  · rfl

theorem d8CRInterior_measurable (ρ : ℝ) (i : CauchyD8CircleRayPiece) :
    MeasurableSet (d8CRInterior ρ i) := by
  cases i
  · exact measurableSet_Ioo
  · exact measurableSet_Ioi

private theorem d8CRTouchCoord_interior (ρ : ℝ) (i : CauchyD8CircleRayPiece)
    (r : Bool) {s : ℝ} (hs : s ∈ d8CRInterior ρ i) :
    d8CRTouchCoord ρ i r s ∈ d8CRTouchSupport ρ i := by
  cases i with
  | inl i =>
    change 0 < s ∧ s < d8OctantWidth ρ at hs
    cases r
    · exact ⟨hs.1,hs.2.le⟩
    · exact ⟨sub_pos.mpr hs.2,sub_le_self _ hs.1.le⟩
  | inr i => exact hs

private theorem d8CR_oppositeRays_pointGap
    (a b ρ : ℝ) (h : 0 ≤ b+ρ) {p q : Bool} (hp : p ≠ q)
    {s t : ℝ} :
    s+t ≤ ‖d8CircleRay a b ρ q t-d8CircleRay a b ρ p s‖ := by
  cases p <;> cases q
  · exact (hp rfl).elim
  · change s+t ≤ ‖cauchyD8UpperOutRay a b ρ t-cauchyD8LowerOutRay a b ρ s‖
    rw [cauchyD8UpperOutRay_eq,cauchyD8LowerOutRay_eq]
    refine le_trans ?_ (Complex.im_le_norm _)
    simp only [cauchyUpperRay,cauchyLowerRay,one_mul,zero_add,Complex.sub_im]
    linarith only [h]
  · change s+t ≤ ‖cauchyD8LowerOutRay a b ρ t-cauchyD8UpperOutRay a b ρ s‖
    rw [norm_sub_rev,cauchyD8UpperOutRay_eq,cauchyD8LowerOutRay_eq]
    refine le_trans ?_ (Complex.im_le_norm _)
    simp only [cauchyUpperRay,cauchyLowerRay,one_mul,zero_add,Complex.sub_im]
    linarith only [h]
  · exact (hp rfl).elim

/-- Each interior target has positive distance from all off-diagonal
source interiors, including both orders of the mixed touching pairs.
At a touching target the chosen gap is one third of distance in the
away-from-contact arclength chart, not a global fixed-offset gap. -/
theorem d8CR_offdiag_interior_gap (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) {s : ℝ} (hs : s ∈ d8CRInterior ρ i) :
    ∃ δ > 0, ∀ t ∈ d8CRInterior ρ j,
      δ ≤ ‖d8CRPoint a b ρ j t - d8CRPoint a b ρ i s‖ := by
  have H := d8CRGeometry_certified a hρ hbr i j
  cases hK : d8CRKind i j with
  | diagonal =>
    rw [hK] at H
    exact (hij H).elim
  | touching r q =>
    rw [hK] at H
    let x := d8CRTouchCoord ρ i r s
    have hx : x ∈ d8CRTouchSupport ρ i := d8CRTouchCoord_interior ρ i r hs
    have hxp : 0 < x := d8CRTouchSupport_pos ρ i hx
    refine ⟨x/3, by positivity, fun t ht => ?_⟩
    let y := d8CRTouchCoord ρ j q t
    have hy : y ∈ d8CRTouchSupport ρ j := d8CRTouchCoord_interior ρ j q ht
    have hyp : 0 < y := d8CRTouchSupport_pos ρ j hy
    have H' := H x hx y hy
    rw [show d8CRTouchCoord ρ i r x = s from d8CRTouchCoord_involutive ρ i r s,
      show d8CRTouchCoord ρ j q y = t from d8CRTouchCoord_involutive ρ j q t,
      norm_sub_rev] at H'
    linarith only [H',hyp]
  | separated =>
    rw [hK] at H
    have hp : 0 < d8CRSepGap ρ i j := by cases i <;> cases j <;> dsimp only [d8CRSepGap] <;> positivity
    refine ⟨_,hp,fun t ht => ?_⟩
    rw [norm_sub_rev]
    exact H s (d8CRInterior_subset ρ i hs) t (d8CRInterior_subset ρ j ht)
  | oppositeRays =>
    rw [hK] at H
    obtain ⟨p,q,hpq,rfl,rfl⟩ := H
    refine ⟨s,hs,fun t ht => ?_⟩
    exact (show s ≤ s+t by linarith only [show 0 < t from ht]).trans
      (d8CR_oppositeRays_pointGap a b ρ (by linarith only [hbr,hρ]) hpq)

/-- The gap extends to every endpoint of the off-diagonal source,
because the source parametrization is continuous. A normal displacement of
at most half this gap therefore misses the entire source, not just a.e. of it. -/
theorem d8CR_offdiag_closedSource_gap (a : ℝ) {b ρ : ℝ}
    (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) {s : ℝ} (hs : s ∈ d8CRInterior ρ i) :
    ∃ δ > 0, ∀ t ∈ closure (d8CRSupport ρ j),
      δ ≤ ‖d8CRPoint a b ρ j t - d8CRPoint a b ρ i s‖ := by
  obtain ⟨δ,hδ,hG⟩ := d8CR_offdiag_interior_gap a hρ hbr hij hs
  have he : closure (d8CRInterior ρ j) = closure (d8CRSupport ρ j) := by
    cases j
    · change closure (Ioo 0 (d8OctantWidth ρ)) = closure (Icc 0 (d8OctantWidth ρ))
      rw [closure_Ioo (ne_of_lt (by positivity : 0 < d8OctantWidth ρ)),
        isClosed_Icc.closure_eq]
    · rfl
  have hc : IsClosed {t : ℝ | δ ≤ ‖d8CRPoint a b ρ j t - d8CRPoint a b ρ i s‖} :=
    isClosed_le continuous_const (((d8CRPoint_continuous a b hρ j).sub continuous_const).norm)
  have H := closure_minimal (show d8CRInterior ρ j ⊆ _ from hG) hc
  rw [he] at H
  exact ⟨δ,hδ,H⟩

/-- For every interior target point and every off-diagonal source piece,
the physical row is absolutely integrable throughout a small complex
neighborhood, and is continuous there at the undisplaced target. The
radius may shrink at vertices. -/
theorem d8CR_offdiag_row_continuous (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) {s : ℝ} (hs : s ∈ d8CRInterior ρ i)
    (σ : ℂ) (f : CauchyArcL2) :
    ∃ r > 0, (∀ z : ℂ, ‖z-d8CRPoint a b ρ i s‖ ≤ r →
      IntegrableOn (fun t => (cauchyArcCauchyScale σ *
        (d8CRVel ρ j t/(d8CRPoint a b ρ j t-z))) * f t) (d8CRSupport ρ j) volume) ∧
    ContinuousAt (fun z : ℂ => ∫ t in d8CRSupport ρ j,
      (cauchyArcCauchyScale σ * (d8CRVel ρ j t/(d8CRPoint a b ρ j t-z))) * f t)
      (d8CRPoint a b ρ i s) := by
  let x := d8CRPoint a b ρ i s
  let η := d8CRPoint a b ρ j
  let w := d8CRVel ρ j
  let R := d8CRSupport ρ j
  have hm : Measurable η := (d8CRPoint_continuous a b hρ j).measurable
  have hw : Measurable w := (d8CRVel_continuous ρ j).measurable
  obtain ⟨δ,hδ,hG⟩ := d8CR_offdiag_closedSource_gap a hρ hbr hij hs
  have hR : MeasurableSet R := by cases j <;> first | exact measurableSet_Icc | exact measurableSet_Ioi
  have hgap : ∀ᵐ t ∂(volume : Measure ℝ).restrict R, δ ≤ ‖η t-x‖ :=
    (ae_restrict_mem hR).mono fun _ ht => hG _ (subset_closure ht)
  have hi : MemLp (fun t => (η t-x)⁻¹) 2 ((volume : Measure ℝ).restrict R) := by
    revert hgap
    rcases j with ⟨p,k⟩ | p
    · intro hgap
      let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 (d8OctantWidth ρ))) :=
        ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      exact MemLp.of_bound ((hm.sub (measurable_const (a := x))).inv.aestronglyMeasurable) δ⁻¹
        (hgap.mono fun t ht => by rw [norm_inv]; exact inv_anti₀ hδ ht)
    · intro hgap
      rw [show η = cauchySeparatedLine (d8CircleRay a b ρ p 0) (d8CircleRadial p)
        from d8CircleRay_affine a b ρ p] at hgap ⊢
      exact cauchyAffineRow_inverse_memLp _ _ _ (d8CircleRadial_unit p) hδ hgap
  have hK : MemLp (fun t => w t/(η t-x)) 2 ((volume : Measure ℝ).restrict R) := by
    refine hi.norm.mono' (hw.div (hm.sub (measurable_const (a := x)))).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      simp only [norm_div,w,d8CRVel_unit,one_div,norm_inv,le_rfl]
  have hbase : IntegrableOn (fun t =>
     (cauchyArcCauchyScale σ * (w t/(η t-x))) * f t) R volume :=
    (hK.const_mul _).integrable_mul ((Lp.memLp f).mono_measure Measure.restrict_le_self)
  exact ⟨δ/2, by positivity, cauchyLocalPhysicalRow_continuous hm hw σ f hδ hgap hbase⟩

/-- Left/right normals are measured in the physical orientation of the
target, not the outward parameter of a reversed piece. -/
def d8CRPhysicalNormalPoint (a b ρ : ℝ) (ε : CauchyD8CircleRayPiece → ℝ)
    (τ h : ℝ) (i : CauchyD8CircleRayPiece) (s : ℝ) : ℂ :=
  d8CRPoint a b ρ i s + ((((ε i*τ)*h : ℝ) : ℂ)*Complex.I)*d8CRVel ρ i s

abbrev d8CRPhysicalNormalBlock (a b ρ : ℝ) (ε : CauchyD8CircleRayPiece → ℝ)
    (τ : ℝ) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (h : ℝ) (i j : CauchyD8CircleRayPiece) : ℝ → ℂ :=
  cauchyPiecewisePhysicalBlockRow (d8CRSupport ρ)
    (d8CRPoint a b ρ) (d8CRVel ρ) (fun j => (ε j : ℂ)) (d8CRPhysicalNormalPoint a b ρ ε τ) f h i j

abbrev d8CRPhysicalNormalRow (a b ρ : ℝ) (ε : CauchyD8CircleRayPiece → ℝ)
    (τ : ℝ) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (h : ℝ) (i : CauchyD8CircleRayPiece) (s : ℝ) : ℂ :=
  ∑ j, d8CRPhysicalNormalBlock a b ρ ε τ f h i j s

/-- The diagonal physical row at positive height is exactly the
previously checked finite-curved or straight-ray L² operator. -/
theorem d8CRDiagonal_physical_normal (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {τ h : ℝ} (hτ : τ = 1 ∨ τ = -1) (hh : 0 < h)
    (i : CauchyD8CircleRayPiece) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece) :
    (d8CRDiagonal a b hρ (ε i) τ h i (f.ofLp i) : ℝ → ℂ) =ᵐ[volume]
      d8CRPhysicalNormalBlock a b ρ ε τ f h i i := by
  have H (s t : ℝ) : d8CRPoint a b ρ i t - d8CRPhysicalNormalPoint a b ρ ε τ h i s =
    d8CRPoint a b ρ i t - d8CRPoint a b ρ i s -
      ((((ε i*τ)*h : ℝ) : ℂ)*Complex.I)*d8CRVel ρ i s := by
    rw [d8CRPhysicalNormalPoint,sub_add_eq_sub_sub]
  have hsign : ε i*τ = 1 ∨ ε i*τ = -1 := by
    rcases hε i with ht | ht <;> rcases hτ with hs | hs <;> simp [ht,hs]
  unfold d8CRPhysicalNormalBlock cauchyPiecewisePhysicalBlockRow
  simp only [H]
  rcases i with ⟨p,k⟩ | p
  · exact cauchyArcNormalOp_physical (d8Octant_shortData a b hρ p k) hh
      (ε (.inl (p,k)) : ℂ) _ hsign (f.ofLp (.inl (p,k)))
  · change (cauchyRayOrientedDiagonalPadded (ε (.inr p)) τ h (f.ofLp (.inr p)) : ℝ → ℂ)
     =ᵐ[volume] _
    apply (cauchyRayOrientedDiagonalPadded_physical
      (γ := d8CircleRay a b ρ p) (u := d8CircleRadial p) ?_ ?_ hh (hε (.inr p)) hτ
      (f.ofLp (.inr p))).2
    · exact norm_ne_zero_iff.1 (by rw [d8CircleRadial_unit]; norm_num)
    · exact cauchyCircleOutRay_sub (d8CircleCenter a b p) (d8CircleRadial p) ρ

/-- Every off-diagonal entry tends to its single physical matrix block,
from the true oriented normal, for both signs of height. -/
theorem d8CR_offdiag_physical_normal (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (τ : ℝ)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) (T : CauchyArcOp)
    (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (hT : (T (f.ofLp j) : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
          (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) (ε j : ℂ) (f.ofLp j)) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i),
      Tendsto (fun h => d8CRPhysicalNormalBlock a b ρ ε τ f h i j s) (𝓝 (0 : ℝ))
        (𝓝 (T (f.ofLp j) s)) := by
  rw [← d8CRInterior_ae ρ i]
  filter_upwards [ae_restrict_mem (d8CRInterior_measurable ρ i),
    hT.filter_mono (ae_mono Measure.restrict_le_self)] with s hs hTs
  obtain ⟨r,hr,hI,hC⟩ := d8CR_offdiag_row_continuous a hρ hbr hij hs (ε j : ℂ) (f.ofLp j)
  have hp := d8CRInterior_subset ρ i hs
  rw [cauchySeparatedPhysicalApply,indicator_of_mem hp] at hTs
  rw [hTs]
  have H : ContinuousAt (fun h => d8CRPhysicalNormalPoint a b ρ ε τ h i s) 0 := by
    unfold d8CRPhysicalNormalPoint
    fun_prop
  have H' : Tendsto (fun h => d8CRPhysicalNormalPoint a b ρ ε τ h i s) (𝓝 (0 : ℝ))
      (𝓝 (d8CRPoint a b ρ i s)) := by
    simpa only [d8CRPhysicalNormalPoint,mul_zero,Complex.ofReal_zero,zero_mul,add_zero] using H.tendsto
  simpa only [d8CRPhysicalNormalBlock,cauchyPiecewisePhysicalBlockRow,indicator_of_mem hp,Function.comp_def] using hC.tendsto.comp H'

/-- For either orientation sign, the off-axis off-diagonal row at every
interior target is an absolutely convergent integral for all sufficiently
small real normal offsets (positive or negative). -/
theorem d8CR_offdiag_normal_integrableLocal (a : ℝ) {b ρ : ℝ}
    (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    {i j : CauchyD8CircleRayPiece} (hij : i ≠ j) {s : ℝ} (hs : s ∈ d8CRInterior ρ i)
    (f : CauchyArcL2) :
    ∃ r > 0, ∀ h : ℝ, |h| ≤ r → IntegrableOn (fun t =>
      (cauchyArcCauchyScale (ε j : ℂ) * (d8CRVel ρ j t /
        (d8CRPoint a b ρ j t - d8CRPhysicalNormalPoint a b ρ ε τ h i s))) * f t)
      (d8CRSupport ρ j) volume := by
  obtain ⟨r,hr,hI,_⟩ := d8CR_offdiag_row_continuous a hρ hbr hij hs (ε j : ℂ) f
  refine ⟨r,hr,fun h hh => hI _ ?_⟩
  have he : |ε i| = 1 := by rcases hε i with hy | hy <;> simp [hy]
  have ht : |τ| = 1 := by rcases hτ with hy | hy <;> simp [hy]
  rw [d8CRPhysicalNormalPoint,add_sub_cancel_left,norm_mul,norm_mul,
    d8CRVel_unit,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,he,ht]
  simpa only [one_mul,mul_one] using hh

/-- On one row/side, a sequence of positive heights tends to zero and
gives the exact assembled boundary value almost everywhere. The
subsequence may depend on the input, row and side; this does not assert
a pointwise limit of the singular diagonal along all normal heights. -/
theorem d8CR_physical_normal_row_ae_subsequence (a : ℝ) {b ρ : ℝ}
    (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (i : CauchyD8CircleRayPiece) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (T : CauchyPaddedBlocks CauchyD8CircleRayPiece)
    (hd : T i i = d8CRDiagonal a b hρ (ε i) τ 0 i)
    (ho : ∀ j, j ≠ i → (T i j (f.ofLp j) : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
          (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) (ε j : ℂ) (f.ofLp j)) :
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] (0 : ℝ)) ∧
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i),
      Tendsto (fun n => d8CRPhysicalNormalRow a b ρ ε τ f (h n) i s) atTop
        (𝓝 ((cauchyContourAssemble T f).ofLp i s)) := by
  classical
  have hD : Tendsto (fun y => d8CRDiagonal a b hρ (ε i) τ y i (f.ofLp i))
      (𝓝[>] (0 : ℝ)) (𝓝 (T i i (f.ofLp i))) := by
    rw [hd]
    exact d8CRDiagonal_strongLimit a b hρ (ε i) τ i (f.ofLp i)
  have hrep : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      (d8CRDiagonal a b hρ (ε i) τ h i (f.ofLp i) : ℝ → ℂ) =ᵐ[volume]
        d8CRPhysicalNormalBlock a b ρ ε τ f h i i :=
    (show ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h from self_mem_nhdsWithin).mono fun _ hh =>
      d8CRDiagonal_physical_normal a b hρ ε hε hτ hh i f
  obtain ⟨h,hh,ha⟩ := cauchyStrongTrace_ae_approach _ (fun h => d8CRPhysicalNormalBlock a b ρ ε τ f h i i)
    _ hD hrep
  refine ⟨h,hh,?_⟩
  have hoff : ∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i), ∀ j, j ≠ i →
      Tendsto (fun y => d8CRPhysicalNormalBlock a b ρ ε τ f y i j s) (𝓝 (0 : ℝ))
        (𝓝 (T i j (f.ofLp j) s)) := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : j = i
    · exact ae_of_all _ fun _ h => (h hj).elim
    · exact (d8CR_offdiag_physical_normal a hρ hbr ε τ (Ne.symm hj) (T i j) f (ho j hj)).mono
        fun _ H _ => H
  have hr := (cauchyPiecewiseAssemble_row_apply_ae T f i).filter_mono
    (ae_mono (Measure.restrict_le_self (s := d8CRSupport ρ i)))
  filter_upwards [ha.filter_mono (ae_mono Measure.restrict_le_self), hoff, hr] with s hdiag hoff' hs
  rw [hs]
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  by_cases hj : j = i
  · subst j
    exact hdiag
  · exact (hoff' j hj).comp (hh.mono_right nhdsWithin_le_nhds)

/-- Identification of any independently established physical sector-side
boundary along the oriented normal with the verified block matrix. Only
the off-diagonal limits are unconditional in the full normal filter. -/
theorem d8CR_physical_normal_row_boundary (a : ℝ) {b ρ : ℝ}
    (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (i : CauchyD8CircleRayPiece) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (T : CauchyPaddedBlocks CauchyD8CircleRayPiece)
    (hd : T i i = d8CRDiagonal a b hρ (ε i) τ 0 i)
    (ho : ∀ j, j ≠ i → (T i j (f.ofLp j) : ℝ → ℂ) =ᵐ[volume]
        cauchySeparatedPhysicalApply (d8CRSupport ρ i) (d8CRSupport ρ j)
          (d8CRPoint a b ρ i) (d8CRPoint a b ρ j) (d8CRVel ρ j) (ε j : ℂ) (f.ofLp j))
    (g : ℝ → ℂ) (hg : ∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i),
      Tendsto (fun h => d8CRPhysicalNormalRow a b ρ ε τ f h i s) (𝓝[>] (0 : ℝ)) (𝓝 (g s))) :
    g =ᵐ[volume.restrict (d8CRSupport ρ i)] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  obtain ⟨h,hh,H⟩ := d8CR_physical_normal_row_ae_subsequence a hρ hbr ε hε hτ i f T hd ho
  filter_upwards [hg,H] with s hs hsub
  exact tendsto_nhds_unique (hs.comp hh) hsub

/-- Verified physical circle/ray boundary matrices on both sides, with
subsequential a.e. existence on each row and exact identification wherever
the full physical normal trace is established. -/
theorem d8CRAssemble_physical_boundary (a : ℝ) {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (ε : CauchyD8CircleRayPiece → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∃ B : ℝ → CauchyPaddedBlocks CauchyD8CircleRayPiece,
      (∀ τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (B τ)‖ ≤ 486) ∧
      (cauchyContourAssemble (B 1) - cauchyContourAssemble (B (-1)) =
        cauchyContourDiag (d8CRJumpProjection ρ)) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ∀ i f,
        ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] (0 : ℝ)) ∧
          ∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i),
            Tendsto (fun n => d8CRPhysicalNormalRow a b ρ ε τ f (h n) i s) atTop
              (𝓝 ((cauchyContourAssemble (B τ) f).ofLp i s))) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ∀ i f g,
        (∀ᵐ s ∂(volume : Measure ℝ).restrict (d8CRSupport ρ i),
          Tendsto (fun h => d8CRPhysicalNormalRow a b ρ ε τ f h i s) (𝓝[>] (0 : ℝ)) (𝓝 (g s))) →
        g =ᵐ[volume.restrict (d8CRSupport ρ i)] ((cauchyContourAssemble (B τ) f).ofLp i : ℝ → ℂ)) := by
  obtain ⟨B,hdiag,hoff,hphys,hn,hjump⟩ := d8CRAssemble_boundary a hρ hbr ε hε
  refine ⟨B,hn,hjump,?_,?_⟩
  · intro τ hτ i f
    exact d8CR_physical_normal_row_ae_subsequence a hρ hbr ε hε hτ i f (B τ) (hdiag i τ)
      (fun j hj => hoff i j (Ne.symm hj) τ ▸ hphys i j (Ne.symm hj) (f.ofLp j))
  · intro τ hτ i f g hg
    exact d8CR_physical_normal_row_boundary a hρ hbr ε hε hτ i f (B τ) (hdiag i τ)
      (fun j hj => hoff i j (Ne.symm hj) τ ▸ hphys i j (Ne.symm hj) (f.ofLp j)) g hg

end Nuttall.DeficitI
