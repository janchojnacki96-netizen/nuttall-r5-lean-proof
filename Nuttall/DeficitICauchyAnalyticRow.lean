import Nuttall.DeficitICauchyCircleRayBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Off-contour analyticity of physical Cauchy rows

A single row is an ordinary Bochner integral at positive distance from its
source. Square integrability of the inverse denominator is only in the
source parameter at a fixed target, not a Hilbert–Schmidt assertion.
Differentiating in the target uses an integrable local majorant, valid
also for non-integrable (but L²) densities on affine rays.
-/

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal BigOperators Topology

namespace Nuttall.DeficitI

/-- Normalized when the orientation and Cauchy scale are in the density. -/
def cauchySourceTransform {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (γ g : α → ℂ) (z : ℂ) : ℂ :=
  ∫ t, g t / (γ t - z) ∂μ

/-- The derivative in the *target* has positive sign for the convention
`(γ t-z)⁻¹`. Both values are actual integrals; the derivative majorant
is `4/δ` times the modulus of the unshifted integrable row. -/
theorem cauchySourceTransform_hasDerivAt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {γ g : α → ℂ} (hγ : Measurable γ)
    (hg : MemLp g 2 μ) {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂μ, δ ≤ ‖γ t - x‖)
    (hinv : MemLp (fun t => (γ t - x)⁻¹) 2 μ) :
    Integrable (fun t => g t/(γ t-x)) μ ∧
    Integrable (fun t => g t/(γ t-x)^2) μ ∧
    HasDerivAt (cauchySourceTransform μ γ g) (∫ t, g t/(γ t-x)^2 ∂μ) x := by
  let F (z : ℂ) (t : α) := g t/(γ t-z)
  let F' (z : ℂ) (t : α) := g t/(γ t-z)^2
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply] using
      hg.aestronglyMeasurable.mul ((hγ.sub (measurable_const (a := z))).inv.aestronglyMeasurable)
  have hFm : AEStronglyMeasurable (F' x) μ := by
    simpa only [F',div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply,Pi.pow_apply] using
      hg.aestronglyMeasurable.mul (((hγ.sub (measurable_const (a := x))).pow_const 2).inv.aestronglyMeasurable)
  have hi : Integrable (F x) μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def] using hg.integrable_mul hinv
  let s := ball x (δ/2)
  have hs : s ∈ 𝓝 x := ball_mem_nhds _ (by positivity)
  have hdist (t : α) (ht : δ ≤ ‖γ t-x‖) (z : ℂ) (hz : z ∈ s) :
      ‖γ t-x‖/2 ≤ ‖γ t-z‖ := by
    have H := norm_sub_le (γ t-z) (x-z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev x z] at H
    have hZ : ‖z-x‖ < δ/2 := by simpa only [s,mem_ball,dist_eq_norm] using hz
    linarith only [H,hZ,ht]
  have hb : ∀ᵐ t ∂μ, ∀ z ∈ s, ‖F' z t‖ ≤ (4/δ)*‖F x t‖ := by
    filter_upwards [hgap] with t ht z hz
    have H := hdist t ht z hz
    have hzδ : δ/2 ≤ ‖γ t-z‖ := (div_le_div_of_nonneg_right ht (by norm_num)).trans H
    have hm : ‖γ t-x‖ * δ ≤ ‖γ t-z‖^2 * 4 := calc
      _ ≤ (2*‖γ t-z‖)*(2*‖γ t-z‖) :=
        mul_le_mul (by linarith only [H]) (by linarith only [hzδ]) hδ.le (by positivity)
      _ = _ := by ring
    simp only [F,F',norm_div,norm_pow]
    have hxp : 0 < ‖γ t-x‖ := hδ.trans_le ht
    calc
      _ ≤ ‖g t‖ / (δ*‖γ t-x‖/4) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity : 0 < δ*‖γ t-x‖/4)
          (by linarith only [hm])
      _ = _ := by field_simp [hδ.ne',hxp.ne']
  have hD : ∀ᵐ t ∂μ, ∀ z ∈ s, HasDerivAt (fun z => F z t) (F' z t) z := by
    filter_upwards [hgap] with t ht z hz
    have hz' : γ t-z ≠ 0 := norm_ne_zero_iff.mp
      ((by linarith only [hδ,ht,hdist t ht z hz]) : 0 < ‖γ t-z‖).ne'
    have h := (((hasDerivAt_const z (γ t)).sub (hasDerivAt_id z)).inv hz').const_mul (g t)
    simpa only [F,F',zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (g t),Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using h
  exact ⟨hi,hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (Eventually.of_forall hF)
    hi hFm hb (hi.norm.const_mul (4/δ)) hD⟩

/-- Finite arclength support needs only a gap to make the inverse kernel
square integrable. -/
theorem cauchySourceInverse_memLp_finite {μ : Measure ℝ} [IsFiniteMeasure μ]
    {γ : ℝ → ℂ} (hγ : Measurable γ) {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂μ, δ ≤ ‖γ t-x‖) :
    MemLp (fun t => (γ t-x)⁻¹) 2 μ :=
  MemLp.of_bound ((hγ.sub (measurable_const (a := x))).inv.aestronglyMeasurable)
    δ⁻¹ (hgap.mono fun _ ht => by rw [norm_inv]; exact inv_anti₀ hδ ht)

/-- A single affine unit-speed ray has an inverse-square row majorant.
The bound uses `t+1 ≤ (1+(‖o-x‖+1)/δ)‖o+td-x‖` on its positive half-line,
so integrability of the density itself is never required. -/
theorem cauchySourceInverse_memLp_ray
    (o d x : ℂ) (hd : ‖d‖ = 1) {R : Set ℝ} (hR : MeasurableSet R) (hpos : R ⊆ Ioi 0)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ᵐ t ∂(volume : Measure ℝ).restrict R,
      δ ≤ ‖cauchySeparatedLine o d t-x‖) :
    MemLp (fun t => (cauchySeparatedLine o d t-x)⁻¹) 2 ((volume : Measure ℝ).restrict R) := by
  let D (t : ℝ) := cauchySeparatedLine o d t-x
  let M := 1+(‖o-x‖+1)/δ
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : Measurable D := by unfold D cauchySeparatedLine; fun_prop
  have H (t : ℝ) (ht : 0 < t) (ht' : δ ≤ ‖D t‖) : t+1 ≤ M*‖D t‖ := by
    have hT := norm_sub_le (D t) (o-x)
    rw [show D t-(o-x) = (t : ℂ)*d by dsimp [D,cauchySeparatedLine]; ring,
      norm_mul,hd,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hT
    have haux : ‖o-x‖+1 ≤ ((‖o-x‖+1)/δ)*‖D t‖ := by
      calc
        _ = ((‖o-x‖+1)/δ)*δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
    dsimp only [M]
    rw [add_mul,one_mul]
    linarith only [hT,haux]
  have htail0 : IntegrableOn (fun u : ℝ => (u^2)⁻¹) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0:ℝ) < 1)).congr_fun
      (fun u hu => by
        have hu' : 0 ≤ u := by linarith only [mem_Ioi.mp hu]
        change u ^ (-2 : ℝ) = (u^2)⁻¹
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,Real.rpow_neg hu',Real.rpow_two])
      measurableSet_Ioi
  have htail : IntegrableOn (fun t : ℝ => ((t+1)^2)⁻¹) (Ioi 0) volume := by
    let T : ℝ → ℝ := fun t => t+1
    have hp : MeasurePreserving T volume volume := measurePreserving_add_right volume 1
    have hpre : T ⁻¹' Ioi 1 = Ioi 0 := by
      ext t
      change (1<t+1) ↔ 0<t
      constructor <;> intro h <;> linarith
    have hP := hp.restrict_preimage (measurableSet_Ioi (a := (1:ℝ)))
    rw [hpre] at hP
    exact (hP.integrable_comp htail0.aestronglyMeasurable).2 htail0
  have hbound : IntegrableOn (fun t : ℝ => M^2 * ((t+1)^2)⁻¹) R volume :=
    IntegrableOn.mono_set (htail.const_mul (M^2)) hpos
  apply (memLp_two_iff_integrable_sq_norm hD.inv.aestronglyMeasurable).2
  refine hbound.mono' (hD.inv.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hR,hgap] with t ht ht'
  have ht0 : 0 < t := hpos ht
  have htD : 0 < ‖D t‖ := hδ.trans_le ht'
  have hI : ‖D t‖⁻¹ ≤ M*(t+1)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by linarith only [ht0] : 0<t+1)).2
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ htD).2 (H t ht0 ht')
  change ‖‖(D t)⁻¹‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_inv]
  exact (pow_le_pow_left₀ (inv_nonneg.mpr htD.le) hI 2).trans_eq (by rw [mul_pow,inv_pow])

/-- Uniform input for the physical analytic Cauchy transform. Inverse
square integrability is local in the target; it is derived from finite
arclength and from the affine-ray envelope in the constructors below. -/
structure CauchyAnalyticSource where
  support : Set ℝ
  support_measurable : MeasurableSet support
  point : ℝ → ℂ
  point_measurable : Measurable point
  tangent : ℝ → ℂ
  tangent_measurable : Measurable tangent
  speedBound : ℝ
  tangent_bound : ∀ t ∈ support, ‖tangent t‖ ≤ speedBound
  inverse_memLp : ∀ (z : ℂ) (δ : ℝ), 0 < δ →
    (∀ t ∈ support, δ ≤ ‖point t-z‖) →
    MemLp (fun t => (point t-z)⁻¹) 2 ((volume : Measure ℝ).restrict support)

/-- No shape condition on the bounded arc except measurable data, bounded
speed, and finite parameter measure; regularity has already gone into
the arclength parametrization. -/
def CauchyAnalyticSource.finiteArc (R : Set ℝ) (hR : MeasurableSet R) (hfin : volume R < ∞)
    (γ v : ℝ → ℂ) (hγ : Measurable γ) (hv : Measurable v) (M : ℝ)
    (hM : ∀ t ∈ R, ‖v t‖ ≤ M) : CauchyAnalyticSource where
  support := R
  support_measurable := hR
  point := γ
  point_measurable := hγ
  tangent := v
  tangent_measurable := hv
  speedBound := M
  tangent_bound := hM
  inverse_memLp := by
    intro z δ hδ hgap
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict R) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact cauchySourceInverse_memLp_finite hγ hδ ((ae_restrict_mem hR).mono hgap)

/-- A positive arclength ray with constant unit tangent. The constant
orientation factor is supplied separately and can be either sign. -/
def CauchyAnalyticSource.ray (R : Set ℝ) (hR : MeasurableSet R) (hpos : R ⊆ Ioi 0)
    (o d : ℂ) (hd : ‖d‖ = 1) : CauchyAnalyticSource where
  support := R
  support_measurable := hR
  point := cauchySeparatedLine o d
  point_measurable := by unfold cauchySeparatedLine; fun_prop
  tangent := fun _ => d
  tangent_measurable := measurable_const
  speedBound := 1
  tangent_bound := fun _ _ => hd.le
  inverse_memLp := fun z δ hδ hgap =>
    cauchySourceInverse_memLp_ray o d z hd hR hpos hδ ((ae_restrict_mem hR).mono hgap)

/-- The closed physical source includes limits of arc endpoints or
unbounded ray segments; points off it have a positive local gap. -/
def CauchyAnalyticSource.closedSource (A : CauchyAnalyticSource) : Set ℂ :=
  closure (A.point '' A.support)

theorem CauchyAnalyticSource.isClosed_closedSource (A : CauchyAnalyticSource) :
    IsClosed A.closedSource := isClosed_closure

theorem CauchyAnalyticSource.gap_of_notMem_closedSource
    (A : CauchyAnalyticSource) {z : ℂ} (hz : z ∉ A.closedSource) :
    ∃ δ > 0, ∀ t ∈ A.support, δ ≤ ‖A.point t-z‖ := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.1 (A.isClosed_closedSource.isOpen_compl.mem_nhds hz)
  refine ⟨δ,hδ,fun t ht => le_of_not_gt fun h => ?_⟩
  have hh : A.point t ∈ ball z δ := by rwa [mem_ball,dist_eq_norm]
  exact hd hh (subset_closure ⟨t,ht,rfl⟩)

/-- The exact oriented physical Cauchy transform with its (1/(2πi))
normalization. -/
def CauchyAnalyticSource.apply (A : CauchyAnalyticSource) (σ : ℂ) (f : CauchyArcL2)
    (z : ℂ) : ℂ :=
  ∫ t in A.support, (cauchyArcCauchyScale σ * (A.tangent t/(A.point t-z))) * f t

/-- Its exact target derivative, with the same physical orientation. -/
def CauchyAnalyticSource.applyDerivative (A : CauchyAnalyticSource)
    (σ : ℂ) (f : CauchyArcL2) (z : ℂ) : ℂ :=
  ∫ t in A.support, (cauchyArcCauchyScale σ * (A.tangent t/(A.point t-z)^2)) * f t

private theorem CauchyAnalyticSource.weighted_memLp (A : CauchyAnalyticSource)
    (σ : ℂ) (f : CauchyArcL2) :
    MemLp (fun t => (cauchyArcCauchyScale σ * A.tangent t)*f t) 2
      ((volume : Measure ℝ).restrict A.support) := by
  let μ := (volume : Measure ℝ).restrict A.support
  have hF : MemLp (f : ℝ → ℂ) 2 μ := (Lp.memLp f).mono_measure Measure.restrict_le_self
  have hM : AEStronglyMeasurable (fun t => (cauchyArcCauchyScale σ * A.tangent t)*f t) μ :=
    ((measurable_const.mul A.tangent_measurable).mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  refine (hF.norm.const_mul (‖cauchyArcCauchyScale σ‖ * A.speedBound)).mono' hM ?_
  filter_upwards [ae_restrict_mem A.support_measurable] with t ht
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A.tangent_bound t ht) (norm_nonneg _)) (norm_nonneg _)

/-- The formula differentiating under the actual arclength Cauchy
integral. Both the original integrand and the derivative are absolutely
integrable, and its normalizing sign has not changed. -/
theorem CauchyAnalyticSource.hasDerivAt_of_gap (A : CauchyAnalyticSource)
    (σ : ℂ) (f : CauchyArcL2) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ t ∈ A.support, δ ≤ ‖A.point t-z‖) :
    IntegrableOn (fun t => (cauchyArcCauchyScale σ * (A.tangent t/(A.point t-z))) * f t)
      A.support volume ∧
    IntegrableOn (fun t => (cauchyArcCauchyScale σ * (A.tangent t/(A.point t-z)^2)) * f t)
      A.support volume ∧ HasDerivAt (A.apply σ f) (A.applyDerivative σ f z) z := by
  have H := cauchySourceTransform_hasDerivAt A.point_measurable (A.weighted_memLp σ f) hδ
    ((ae_restrict_mem A.support_measurable).mono hgap) (A.inverse_memLp z δ hδ hgap)
  have he (k : ℂ) (t : ℝ) :
      (cauchyArcCauchyScale σ * A.tangent t)*f t / k =
      (cauchyArcCauchyScale σ * (A.tangent t/k))*f t := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  have hfun : cauchySourceTransform (volume.restrict A.support) A.point
      (fun t => (cauchyArcCauchyScale σ * A.tangent t)*f t) = A.apply σ f := by
    funext x
    simp only [cauchySourceTransform,CauchyAnalyticSource.apply,he]
  rw [hfun] at H
  simpa only [CauchyAnalyticSource.applyDerivative,IntegrableOn,he] using H

theorem CauchyAnalyticSource.hasDerivAt_offContour (A : CauchyAnalyticSource)
    (σ : ℂ) (f : CauchyArcL2) {z : ℂ} (hz : z ∉ A.closedSource) :
    HasDerivAt (A.apply σ f) (A.applyDerivative σ f z) z := by
  obtain ⟨δ,hδ,hgap⟩ := A.gap_of_notMem_closedSource hz
  exact (A.hasDerivAt_of_gap σ f hδ hgap).2.2

theorem CauchyAnalyticSource.analyticOnNhd_offContour (A : CauchyAnalyticSource)
    (σ : ℂ) (f : CauchyArcL2) :
    AnalyticOnNhd ℂ (A.apply σ f) A.closedSourceᶜ := by
  apply DifferentiableOn.analyticOnNhd _ A.isClosed_closedSource.isOpen_compl
  exact fun z hz => (A.hasDerivAt_offContour σ f hz).differentiableAt.differentiableWithinAt

section FiniteSum

variable {ι : Type*} [Fintype ι]

/-- Holomorphy and exact derivative of the sum of genuine arc and ray
integrals on the complement of the union of closed physical pieces. -/
theorem cauchyFiniteContour_hasDerivAt (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (f : ι → CauchyArcL2) {z : ℂ}
    (hz : z ∉ ⋃ i, (A i).closedSource) :
    HasDerivAt (fun z => ∑ i, (A i).apply (σ i) (f i) z)
      (∑ i, (A i).applyDerivative (σ i) (f i) z) z := by
  exact HasDerivAt.fun_sum fun i _ =>
    (A i).hasDerivAt_offContour (σ i) (f i) (fun hi => hz (mem_iUnion_of_mem i hi))

theorem cauchyFiniteContour_analyticOnNhd (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (f : ι → CauchyArcL2) :
    AnalyticOnNhd ℂ (fun z => ∑ i, (A i).apply (σ i) (f i) z) (⋃ i, (A i).closedSource)ᶜ := by
  have hc : IsClosed (⋃ i, (A i).closedSource) :=
    isClosed_iUnion_of_finite fun i => (A i).isClosed_closedSource
  have hd : DifferentiableOn ℂ (fun z => ∑ i, (A i).apply (σ i) (f i) z)
      (⋃ i, (A i).closedSource)ᶜ :=
    fun _ hz => (cauchyFiniteContour_hasDerivAt A σ f hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd hc.isOpen_compl

end FiniteSum

/-- The actual circle octants and vertical rays, with the original
parameters and orientation handled by the coefficient of each source. -/
def d8CRAnalyticSource (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (j : CauchyD8CircleRayPiece) :
    CauchyAnalyticSource := by
  rcases j with ⟨p,k⟩ | p
  · exact CauchyAnalyticSource.finiteArc (Icc 0 (d8OctantWidth ρ)) measurableSet_Icc
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      (d8Octant a b ρ p k) (d8OctantVel ρ p k)
      (d8CRPoint_continuous a b hρ (.inl (p,k))).measurable
      (d8CRVel_continuous ρ (.inl (p,k))).measurable 1
      (fun t _ => (d8CRVel_unit ρ (.inl (p,k)) t).le)
  · exact CauchyAnalyticSource.ray (Ioi 0) measurableSet_Ioi Subset.rfl
      (d8CircleRay a b ρ p 0) (d8CircleRadial p) (d8CircleRadial_unit p)

theorem d8CRAnalyticSource_support (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (j : CauchyD8CircleRayPiece) :
    (d8CRAnalyticSource a b hρ j).support = d8CRSupport ρ j := by
  rcases j with ⟨p,k⟩ | p <;> rfl

theorem d8CRAnalyticSource_point (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (j : CauchyD8CircleRayPiece) :
    (d8CRAnalyticSource a b hρ j).point = d8CRPoint a b ρ j := by
  rcases j with ⟨p,k⟩ | p
  · rfl
  · exact (d8CircleRay_affine a b ρ p).symm

theorem d8CRAnalyticSource_tangent (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (j : CauchyD8CircleRayPiece) :
    (d8CRAnalyticSource a b hρ j).tangent = d8CRVel ρ j := by
  rcases j with ⟨p,k⟩ | p <;> rfl

/-- The single complex function whose evaluations on the true normal
agree with the rows of the physical circle/ray approach. -/
def d8CRAnalyticTransform (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : CauchyD8CircleRayPiece → ℝ)
    (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece) (z : ℂ) : ℂ :=
  ∑ j, (d8CRAnalyticSource a b hρ j).apply (ε j : ℂ) (f.ofLp j) z

theorem d8CRAnalyticTransform_analyticOnNhd (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : CauchyD8CircleRayPiece → ℝ) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece) :
    AnalyticOnNhd ℂ (d8CRAnalyticTransform a b hρ ε f)
      (⋃ j, (d8CRAnalyticSource a b hρ j).closedSource)ᶜ :=
  cauchyFiniteContour_analyticOnNhd (d8CRAnalyticSource a b hρ) (fun j => (ε j : ℂ)) f.ofLp

theorem d8CRAnalyticTransform_physical_normal (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (ε : CauchyD8CircleRayPiece → ℝ) (f : CauchyFiniteArcContourL2 CauchyD8CircleRayPiece)
    (h τ : ℝ) (i : CauchyD8CircleRayPiece) {s : ℝ} (hs : s ∈ d8CRSupport ρ i) :
    d8CRAnalyticTransform a b hρ ε f (d8CRPhysicalNormalPoint a b ρ ε τ h i s) =
      d8CRPhysicalNormalRow a b ρ ε τ f h i s := by
  unfold d8CRAnalyticTransform
  apply Finset.sum_congr rfl
  intro j _
  simp only [CauchyAnalyticSource.apply,d8CRAnalyticSource_point,d8CRAnalyticSource_tangent,
    d8CRAnalyticSource_support,d8CRPhysicalNormalBlock,cauchyPiecewisePhysicalBlockRow,indicator_of_mem hs]

/-- Far-field first-moment estimate on directions with a gap proportional
to the target modulus. The expansion begins at minus the total weighted
density divided by the target, since the denominator is source minus
target. No expansion is claimed near an unbounded ray. -/
theorem cauchySourceTransform_farField_firstMoment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {γ g : α → ℂ} (hγ : Measurable γ)
    (hg : Integrable g μ) (hm : Integrable (fun t => ‖γ t‖ * ‖g t‖) μ)
    {z : ℂ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ᵐ t ∂μ, c*‖z‖ ≤ ‖γ t-z‖) :
    Integrable (fun t => g t/(γ t-z)) μ ∧
    ‖cauchySourceTransform μ γ g z + (∫ t, g t ∂μ)/z‖ ≤
      (∫ t, ‖γ t‖ * ‖g t‖ ∂μ) / (c * ‖z‖^2) := by
  let F (t : α) := g t/(γ t-z)
  let G (t : α) := g t/z
  let M (t : α) := ‖γ t‖*‖g t‖
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcz : 0 < c*‖z‖ := mul_pos hc hzp
  have hK : AEStronglyMeasurable F μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply] using
      hg.aestronglyMeasurable.mul
        ((hγ.sub (measurable_const (a := z))).inv.aestronglyMeasurable)
  have hFi : Integrable F μ := by
    refine (hg.norm.div_const (c*‖z‖)).mono' hK ?_
    filter_upwards [hgap] with t ht
    simpa only [F,norm_div] using div_le_div_of_nonneg_left (norm_nonneg (g t)) hcz ht
  have hGi : Integrable G μ := hg.div_const z
  have hD (t : α) (ht : c*‖z‖ ≤ ‖γ t-z‖) :
      ‖F t+G t‖ ≤ M t/(c*‖z‖^2) := by
    have hne : γ t-z ≠ 0 := (norm_pos_iff.mp (hcz.trans_le ht))
    have hEq : F t+G t = (γ t*g t)/(z*(γ t-z)) := by
      unfold F G
      field_simp [hz,hne]
      ring
    rw [hEq,norm_div,norm_mul,norm_mul]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    calc
      c*‖z‖^2 = ‖z‖*(c*‖z‖) := by ring
      _ ≤ ‖z‖*‖γ t-z‖ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  refine ⟨hFi,?_⟩
  have he : cauchySourceTransform μ γ g z + (∫ t, g t ∂μ)/z = ∫ t, F t+G t ∂μ := by
    rw [integral_add hFi hGi, cauchySourceTransform]
    simp only [F,G,integral_div]
  rw [he,← integral_div]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hFi.add hGi).norm (hm.div_const _) (hgap.mono hD))

end Nuttall.DeficitI
