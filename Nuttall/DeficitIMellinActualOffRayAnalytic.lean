import Nuttall.DeficitIMellinActualExteriorTails

/-! The actual j=0 source minus its one singular same-ray piece.
Only the literal height restriction is used. The finite graph and
opposite ray satisfy one imaginary gap, so this part requires L¹
only and has a regular value on the target ray itself. -/
namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Regroup the middle and opposite source pieces of the literal
j=0 split into one restricted height measure. The tip at this
threshold has zero height measure. -/
def physicalMellinOffRayHeights (b σ : ℝ) : Set ℝ :=
  {y | σ*y≤b}

/-- The normalized j=0 source with only the indicated heights. -/
def physicalMellinY₂HeightPart (q p : ℕ) (a b d ε : ℝ) (χ : ℝ→ℝ)
    (c : Fin p → ℂ) (S : Set ℝ) (w : ℂ) : ℂ :=
  cauchyArcCauchyScale 1*cauchySourceTransform (volume.restrict S) (physicalMomentPoint a b χ)
    (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) w

theorem physicalMellin_offRayHeights_upper (b : ℝ) :
    physicalMellinOffRayHeights b 1=Iic b := by
  ext y
  change (1*y≤b) ↔ y≤b
  rw [one_mul]

theorem physicalMellin_offRayHeights_lower (b : ℝ) :
    physicalMellinOffRayHeights b (-1)=Ici (-b) := by
  ext y
  change (-1*y≤b) ↔ -b≤y
  constructor <;> intro h <;> linarith only [h]

private theorem physicalMomentPoint_im (a b : ℝ) (χ : ℝ→ℝ) (y : ℝ) :
    (physicalMomentPoint a b χ y).im=y := by
  unfold physicalMomentPoint
  split <;> exact cartPoint_im _ _

/- An L¹ source suffices for the ordinary (off-diagonal) Cauchy
derivative when the entire source has a common nonzero gap.
The existing norm-of-gap lemma supplies the initial integrability;
the derivative is dominated by the same L¹ density with δ/2 gap. -/
set_option backward.isDefEq.respectTransparency.types false in
private theorem cauchySourceTransform_hasDerivAt_of_gap_l1
    {μ : Measure ℝ} {γ g : ℝ→ℂ} (hγ : Measurable γ)
    (hg : Integrable g μ) {w : ℂ} {δ : ℝ} (hδ : 0<δ)
    (hgap : ∀ᵐ y ∂μ, δ≤‖γ y-w‖) :
    HasDerivAt (cauchySourceTransform μ γ g) (∫ y, g y/(γ y-w)^2 ∂μ) w := by
  let F (z : ℂ) (y : ℝ) := g y/(γ y-z)
  let F' (z : ℂ) (y : ℝ) := g y/(γ y-z)^2
  let B := Metric.ball w (δ/2)
  have hB : B∈𝓝 w := Metric.ball_mem_nhds _ (half_pos hδ)
  have hF (z : ℂ) : AEStronglyMeasurable (F z) μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply] using
      hg.aestronglyMeasurable.mul ((hγ.sub (measurable_const (a:=z))).inv.aestronglyMeasurable)
  have hF' : AEStronglyMeasurable (F' w) μ := by
    simpa only [F',div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply,Pi.pow_apply] using
      hg.aestronglyMeasurable.mul
        (((hγ.sub (measurable_const (a:=w))).pow_const 2).inv.aestronglyMeasurable)
  have hI : Integrable (F w) μ :=
    (cauchySourceTransform_integrable_norm_of_gap hγ hg hδ hgap).1
  have hgapB (y : ℝ) (hy : δ≤‖γ y-w‖) (z : ℂ) (hz : z∈B) :
      δ/2≤‖γ y-z‖ := by
    have H := norm_sub_le (γ y-z) (w-z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev w z] at H
    have hdist : ‖z-w‖<δ/2 := by simpa only [B,Metric.mem_ball,dist_eq_norm] using hz
    linarith only [H,hy,hdist]
  have hDom : ∀ᵐ y ∂μ, ∀ z∈B, ‖F' z y‖≤‖g y‖/(δ/2)^2 := by
    filter_upwards [hgap] with y hy z hz
    have H := hgapB y hy z hz
    simp only [F',norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (half_pos hδ).le H 2)
  have hDeriv : ∀ᵐ y ∂μ, ∀ z∈B, HasDerivAt (fun z => F z y) (F' z y) z := by
    filter_upwards [hgap] with y hy z hz
    have hNZ : γ y-z≠0 := norm_ne_zero_iff.mp
      ((half_pos hδ).trans_le (hgapB y hy z hz)).ne'
    have H := (((hasDerivAt_const z (γ y)).sub (hasDerivAt_id z)).inv hNZ).const_mul (g y)
    simpa only [F,F',zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (g y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using H
  have hMain : Integrable (F' w) μ ∧
      HasDerivAt (fun z : ℂ => ∫ y, F z y ∂μ) (∫ y, F' w y ∂μ) w :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hB
      (Eventually.of_forall hF) hI hF' hDom (hg.norm.div_const ((δ/2)^2)) hDeriv
  unfold cauchySourceTransform
  exact hMain.2

private theorem physicalMellinY₂_eq_parts_of_integrable
    {q p : ℕ} {a b d ε : ℝ} {χ : ℝ→ℝ} (c : Fin p → ℂ)
    {S : Set ℝ} (hS : MeasurableSet S) (w : ℂ)
    (hI : Integrable (fun y =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) y/(physicalMomentPoint a b χ y-w))) :
    physicalMellinY₂ q p a b d ε χ c w =
      physicalMellinY₂HeightPart q p a b d ε χ c Sᶜ w +
        physicalMellinY₂HeightPart q p a b d ε χ c S w := by
  have h := integral_add_compl (s:=S) hS hI
  unfold physicalMellinY₂ physicalMellinY₂HeightPart cauchySourceTransform
  rw [←h,mul_add,add_comm]

/-- The actual off-ray term is analytic once its literal source
density is in L¹. The original graph and the same endpoint labels
are retained. Neither the cut radius nor a boundary limit of the
singular same-ray term is an input. -/
theorem actual_mellin_offRay_analytic_split_and_limit_of_integrable
    {q p : ℕ} {a b d ε σ : ℝ} {χ : ℝ→ℝ} (c : Fin p → ℂ)
    (hσ : σ=1 ∨ σ= -1)
    (hGraph : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hDensity : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε))) :
    let S := physicalMellinOffRayHeights b σ
    let H := physicalMellinY₂HeightPart q p a b d ε χ c S
    AnalyticOnNhd ℂ H {w : ℂ | b<σ*w.im} ∧
      (∀ w∉range (physicalMomentPoint a b χ), physicalMellinY₂ q p a b d ε χ c w =
        physicalMellinY₂HeightPart q p a b d ε χ c Sᶜ w+H w) ∧
      ∀ s : ℝ, 0<s →
        Tendsto (fun x : ℝ => H (physicalMellinTailPoint a b σ x s)) (𝓝 0)
          (𝓝 (H (physicalMellinTailPoint a b σ 0 s))) := by
  intro S H
  let γ := physicalMomentPoint a b χ
  let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight q d ε)
  have hγ : Continuous γ := physicalMomentPoint_continuous hGraph hEnds
  have hg : Integrable g := hDensity
  have hS : MeasurableSet S := by
    change MeasurableSet {y : ℝ | σ*y≤b}
    exact measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hOpen : IsOpen {w : ℂ | b<σ*w.im} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have hHol : AnalyticOnNhd ℂ H {w : ℂ | b<σ*w.im} := by
    apply DifferentiableOn.analyticOnNhd _ hOpen
    intro w hw
    let e := σ*w.im-b
    have hw' : b<σ*w.im := hw
    have he : 0<e := sub_pos.mpr hw'
    have hGap : ∀ᵐ y ∂(volume.restrict S), e≤‖γ y-w‖ := by
      filter_upwards [ae_restrict_mem (μ:=volume) hS] with y hy
      have hy' : σ*y≤b := hy
      have H₁ : σ*(w.im-y)≤|y-w.im| := by
        rcases hσ with hσ|hσ
        · rw [hσ,one_mul,← neg_sub y w.im]
          exact neg_le_abs _
        · rw [hσ,neg_one_mul,neg_sub]
          exact le_abs_self _
      calc
        e ≤ σ*(w.im-y) := by
          dsimp only [e]
          rw [mul_sub]
          exact sub_le_sub_left hy' _
        _ ≤ |y-w.im| := H₁
        _ ≤ ‖γ y-w‖ := by
          have J := Complex.abs_im_le_norm (γ y-w)
          simpa only [Complex.sub_im,γ,physicalMomentPoint_im] using J
    have hD := cauchySourceTransform_hasDerivAt_of_gap_l1 hγ.measurable
      (hg.integrableOn (s:=S)) he hGap
    exact (hD.const_mul (cauchyArcCauchyScale 1)).differentiableAt.differentiableWithinAt
  refine ⟨hHol,?_,?_⟩
  · intro w hw
    exact physicalMellinY₂_eq_parts_of_integrable c hS w
      (integrable_physicalMoment_div_of_off_source hGraph hEnds hg hw)
  · intro s hs
    let w₀ := physicalMellinTailPoint a b σ 0 s
    have hw₀ : w₀∈{w : ℂ | b<σ*w.im} := by
      change b<σ*(physicalMellinTailPoint a b σ 0 s).im
      rw [physicalMellinTailPoint,cartPoint_im]
      rcases hσ with hσ|hσ <;> rw [hσ] <;> norm_num <;> linarith only [hs]
    have hx : Continuous (fun x : ℝ => physicalMellinTailPoint a b σ x s) := by
      unfold physicalMellinTailPoint cartPoint
      fun_prop
    exact ((hHol w₀ hw₀).continuousAt.tendsto.comp (hx.tendsto (0:ℝ)))

/-- On the same physical source as D1/D7, the nonsingular part
(combined middle and opposite tail) is analytic through every
regular target ray point. Its value at x=0 is the pointwise
normal limit on either bank. The exact whole-source equality is
stated only off the original source. No L²/contact assumption. -/
theorem actual_mellin_offRay_analytic_split_and_limit
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M σ : ℝ} {p : ℕ} {χ : ℝ→ℝ} (c : Fin p → ℂ)
    (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let S := physicalMellinOffRayHeights b σ
    let H := physicalMellinY₂HeightPart q p a b d ε χ c S
    AnalyticOnNhd ℂ H {w : ℂ | b<σ*w.im} ∧
      (∀ w∉range (physicalMomentPoint a b χ), physicalMellinY₂ q p a b d ε χ c w =
        physicalMellinY₂HeightPart q p a b d ε χ c Sᶜ w+H w) ∧
      ∀ s : ℝ, 0<s →
        Tendsto (fun x : ℝ => H (physicalMellinTailPoint a b σ x s)) (𝓝 0)
          (𝓝 (H (physicalMellinTailPoint a b σ 0 s))) := by
  intro ε d ρ Kmax U HT HS
  have hg : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) := by
    simpa only [pow_zero,one_mul] using
      physicalMellin_weightedSource_integrable_of_tube (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
        hq t hX c HT HS 0
  exact actual_mellin_offRay_analytic_split_and_limit_of_integrable (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε)
    (χ:=χ) c hσ HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩ hg

end

#print axioms Nuttall.DeficitI.actual_mellin_offRay_analytic_split_and_limit_of_integrable
#print axioms Nuttall.DeficitI.actual_mellin_offRay_analytic_split_and_limit

end Nuttall.DeficitI
