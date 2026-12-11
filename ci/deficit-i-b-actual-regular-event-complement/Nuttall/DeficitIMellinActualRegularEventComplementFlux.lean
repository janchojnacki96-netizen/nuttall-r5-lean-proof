import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

/-- An ordinary compact regular complement of a horizontal event
slice has stable flux even when both endpoints and the height move.
The affine parameter finds the dominating function from compactness;
no absolute-integrability bound on a whole contour is assumed. -/
theorem graphHorizontal_tendsto_of_compact_regular_box
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Q : Set ℂ} (hQ : IsCompact Q) (f : ℂ→ℂ) (hf : ContinuousOn f Q)
    {a b y : ι→ℝ} {a₀ b₀ y₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) (hy : Tendsto y l (𝓝 y₀))
    (hP : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (a i:ℂ)+(t:ℂ)*((b i:ℂ)-(a i:ℂ))+(y i:ℂ)*I∈Q)
    (hP₀ : ∀ t∈Icc (0:ℝ) 1, (a₀:ℂ)+(t:ℂ)*((b₀:ℂ)-(a₀:ℂ))+(y₀:ℂ)*I∈Q) :
    Tendsto (fun i => graphHorizontal f (y i) (a i) (b i)) l
      (𝓝 (graphHorizontal f y₀ a₀ b₀)) := by
  let R (i : ι) : ℂ := ((b i-a i:ℝ):ℂ)
  let R₀ : ℂ := ((b₀-a₀:ℝ):ℂ)
  let X (i : ι) (t : ℝ) : ℂ := (a i:ℂ)+(t:ℂ)*R i+(y i:ℂ)*I
  let X₀ (t : ℝ) : ℂ := (a₀:ℂ)+(t:ℂ)*R₀+(y₀:ℂ)*I
  have hg : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1, X i t∈Q := by
    simpa only [X,R,Complex.ofReal_sub] using hP
  have hg₀ : ∀ t∈Icc (0:ℝ) 1, X₀ t∈Q := by
    simpa only [X₀,R₀,Complex.ofReal_sub] using hP₀
  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn hf
  have hC₀ : 0≤C := (norm_nonneg _).trans (hC _ (hg₀ 0 (by norm_num)))
  have hRt : Tendsto R l (𝓝 R₀) := Complex.continuous_ofReal.continuousAt.tendsto.comp (hb.sub ha)
  have hR : ∀ᶠ i in l, ‖R i‖≤‖R₀‖+1 :=
    (hRt.norm.eventually (Iio_mem_nhds (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1)))).mono (fun _ hi => hi.le)
  have hXt (t : ℝ) : Tendsto (fun i => X i t) l (𝓝 (X₀ t)) := by
    have ha' : Tendsto (fun i => (a i:ℂ)) l (𝓝 (a₀:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ha
    have hy' : Tendsto (fun i => (y i:ℂ)) l (𝓝 (y₀:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hy
    exact (ha'.add (tendsto_const_nhds.mul hRt)).add (hy'.mul tendsto_const_nhds)
  let F (i : ι) (t : ℝ) := R i*f (X i t)
  let F₀ (t : ℝ) := R₀*f (X₀ t)
  have hLimit : Tendsto (fun i => ∫ t in (0:ℝ)..1, F i t) l
      (𝓝 (∫ t in (0:ℝ)..1, F₀ t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (‖R₀‖+1)*C)
    · filter_upwards [hg] with i hi
      have hXc : Continuous (X i) := by
        unfold X
        fun_prop
      have hF : ContinuousOn (F i) (Icc (0:ℝ) 1) :=
        continuousOn_const.mul (hf.comp hXc.continuousOn hi)
      exact (hF.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [hg,hR] with i hi hRi
      exact Filter.Eventually.of_forall fun t ht =>
        (norm_mul_le _ _).trans (mul_le_mul hRi (hC _ (hi t (by
          rw [uIoc_of_le zero_le_one] at ht
          exact Ioc_subset_Icc_self ht))) (norm_nonneg _) (by positivity))
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t ht => by
        have ht' : t∈Icc (0:ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact Ioc_subset_Icc_self ht
        have hWithin : Tendsto (fun i => X i t) l (𝓝[Q] (X₀ t)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hXt t,hg.mono (fun _ hi => hi t ht')⟩
        exact hRt.mul ((hf _ (hg₀ t ht')).tendsto.comp hWithin)
  have he (i : ι) : (∫ t in (0:ℝ)..1, F i t) = graphHorizontal f (y i) (a i) (b i) := by
    simpa only [F, X, R, Complex.ofReal_sub] using
      graphHorizontal_affine f (y i) (a i) (b i)
  have he₀ : (∫ t in (0:ℝ)..1, F₀ t) = graphHorizontal f y₀ a₀ b₀ := by
    simpa only [F₀, X₀, R₀, Complex.ofReal_sub] using
      graphHorizontal_affine f y₀ a₀ b₀
  simpa only [he,he₀] using hLimit

/-- Apply ordinary event-slice convergence on the genuine compact
regular part of one actual fixed-label physical face off the
original source. This derives a bound for the actual H-weighted
integrand, with no presumed global selector, contour limit, or
zero contribution of the excised node neighborhoods. -/
theorem actual_mellin_fixed_label_moving_horizontal_regular_complement
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W Q : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (r : Option Bool) (hComp : IsCompact Q) (hw : w∉Q)
    (hOff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ))
    {xL xR y : ι→ℝ} {L₀ R₀ y₀ : ℝ}
    (hL : Tendsto xL l (𝓝 L₀)) (hR : Tendsto xR l (𝓝 R₀)) (hy : Tendsto y l (𝓝 y₀))
    (hP : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (xL i:ℂ)+(t:ℂ)*((xR i:ℂ)-(xL i:ℂ))+(y i:ℂ)*I∈Q)
    (hP₀ : ∀ t∈Icc (0:ℝ) 1, (L₀:ℂ)+(t:ℂ)*((R₀:ℂ)-(L₀:ℂ))+(y₀:ℂ)*I∈Q) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → (∀ z∈Q, 128≤d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, let h := fun z => H z j/(z-w)
      Tendsto (fun i => graphHorizontal h (y i) (xL i) (xR i)) l
        (𝓝 (graphHorizontal h y₀ L₀ R₀)) := by
  intro ε d H hdEq hA hQclear hg j hF
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a<χ s := (HS.graph.graph_value s hs).1
  have hH : ContinuousOn (fun z => H z j) Q := by
    intro z hz
    have hCut : z∉curvedCut b χ := by
      intro he
      apply hOff z hz
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl he
    have hc : ContinuousAt H z :=
      actual_mellin_outer_lip_fixed_label_H_continuousAt hq c τ hX ell r
        hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut (hOff z hz)
        HT HS hdEq hA (hQclear z hz) hg
    exact ((continuous_apply j).continuousAt.comp hc).continuousWithinAt
  have hC : ContinuousOn hF Q :=
    hH.div (continuous_id.continuousOn.sub continuousOn_const) (fun z hz =>
      sub_ne_zero.mpr (fun e => hw (e ▸ hz)))
  exact graphHorizontal_tendsto_of_compact_regular_box hComp hF hC hL hR hy hP hP₀

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphHorizontal_tendsto_of_compact_regular_box
#print axioms Nuttall.DeficitI.actual_mellin_fixed_label_moving_horizontal_regular_complement
