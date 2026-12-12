import Nuttall.DeficitICauchyLensEndpointBlock
import Nuttall.DeficitICauchyParameterTransport

/-!
# Compression to translated physical arclength cells

A previously bounded Cauchy row on two parent pieces can be restricted to
subcells without constructing a new kernel estimate. Both local parameters
are translated arclength; the source velocity and source orientation are
pulled back unchanged. All spaces are padded full-line L² spaces.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

theorem cauchyArcTranslate_measurePreserving (a : ℝ) :
    MeasurePreserving (fun s : ℝ => a+s) volume volume :=
  measurePreserving_add_left volume a

/-- Pull back a full-line density along translation by the arclength offset. -/
def cauchyArcTranslate (a : ℝ) : CauchyArcL2 →ₗᵢ[ℂ] CauchyArcL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s => a+s) (cauchyArcTranslate_measurePreserving a)

theorem cauchyArcTranslate_ae (a : ℝ) (f : CauchyArcL2) :
    (cauchyArcTranslate a f : ℝ → ℂ) =ᵐ[volume] fun s => f (a+s) :=
  Lp.coeFn_compMeasurePreserving f (cauchyArcTranslate_measurePreserving a)

private theorem cauchyArcSubcellProjection_apply_le {S : Set ℝ} (hS : MeasurableSet S)
    (f : CauchyArcL2) : ‖cauchyLpSupportProjection volume hS f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm (cauchyLpSupportProjection volume hS) f).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (cauchyLpSupportProjection_norm_le (μ := (volume : Measure ℝ)) hS) (norm_nonneg f))

/-- Zero-extend translated source data into the parent, apply the parent
operator, then restrict to the translated target cell. -/
def cauchyArcSubcellCompress (a b : ℝ) {S₀ R₀ : Set ℝ}
    (hS₀ : MeasurableSet S₀) (hR₀ : MeasurableSet R₀) (T : CauchyArcOp) : CauchyArcOp :=
  (cauchyLpSupportProjection volume hS₀).comp
    ((cauchyArcTranslate a).toContinuousLinearMap.comp
      (T.comp ((cauchyArcTranslate (-b)).toContinuousLinearMap.comp
        (cauchyLpSupportProjection volume hR₀))))

theorem cauchyArcSubcellCompress_norm_le (a b : ℝ) {S₀ R₀ : Set ℝ}
    (hS₀ : MeasurableSet S₀) (hR₀ : MeasurableSet R₀) (T : CauchyArcOp) :
    ‖cauchyArcSubcellCompress a b hS₀ hR₀ T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f => ?_
  let g := cauchyArcTranslate (-b) (cauchyLpSupportProjection volume hR₀ f)
  change ‖cauchyLpSupportProjection volume hS₀ (cauchyArcTranslate a (T g))‖ ≤ ‖T‖*‖f‖
  have hg : ‖g‖ ≤ ‖f‖ := by
    change ‖cauchyArcTranslate (-b) (cauchyLpSupportProjection volume hR₀ f)‖ ≤ ‖f‖
    rw [LinearIsometry.norm_map]
    exact cauchyArcSubcellProjection_apply_le hR₀ f
  calc
    _ ≤ ‖cauchyArcTranslate a (T g)‖ := cauchyArcSubcellProjection_apply_le hS₀ _
    _ = ‖T g‖ := (cauchyArcTranslate a).norm_map _
    _ ≤ ‖T‖*‖g‖ := ContinuousLinearMap.le_opNorm T g
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (norm_nonneg T)

/-- The compressed map has the exact normalized Cauchy integral on the
translated pieces. In particular this is valid with just one finite cell:
the other member can be the unshifted whole ray. -/
theorem cauchyArcSubcellCompress_physical (a b : ℝ) {S R S₀ R₀ : Set ℝ}
    (hS₀ : MeasurableSet S₀) (hR₀ : MeasurableSet R₀)
    (hS : MapsTo (fun s : ℝ => a+s) S₀ S) (hR : MapsTo (fun t : ℝ => b+t) R₀ R)
    {γ η w : ℝ → ℂ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep S R γ η w σ T) :
    CauchyEndpointBlockRep S₀ R₀ (fun s => γ (a+s)) (fun t => η (b+t))
      (fun t => w (b+t)) σ (cauchyArcSubcellCompress a b hS₀ hR₀ T) := by
  intro f
  let p := cauchyLpSupportProjection volume hR₀ f
  let g := cauchyArcTranslate (-b) p
  let K (s t : ℝ) := cauchyArcCauchyScale σ * (w t / (η t - γ s))
  have hg : (g : ℝ → ℂ) =ᵐ[volume] fun t => R₀.indicator (f : ℝ → ℂ) (-b+t) :=
    (cauchyArcTranslate_ae (-b) p).trans
      ((cauchyArcTranslate_measurePreserving (-b)).quasiMeasurePreserving.ae_eq_comp
        (cauchyLpSupportProjection_ae hR₀ f))
  have ht := (cauchyArcTranslate_measurePreserving a).quasiMeasurePreserving.ae_eq_comp (hT g)
  filter_upwards [cauchyLpSupportProjection_ae hS₀ (cauchyArcTranslate a (T g)),
    cauchyArcTranslate_ae a (T g), ht] with s hsA hsB hsC
  change cauchyArcSubcellCompress a b hS₀ hR₀ T f s =
    S₀.indicator (fun x => ∫ t in R₀, K (a+x) (b+t) * f t) s
  change cauchyArcSubcellCompress a b hS₀ hR₀ T f s =
    S₀.indicator (fun x => cauchyArcTranslate a (T g) x) s at hsA
  change T g (a+s) = S.indicator (fun x => ∫ t in R, K x t * g t) (a+s) at hsC
  rw [hsA]
  by_cases hs : s ∈ S₀
  · rw [indicator_of_mem hs, indicator_of_mem hs, hsB, hsC, indicator_of_mem (hS hs)]
    let F (t : ℝ) := K (a+s) t * R₀.indicator (f : ℝ → ℂ) (-b+t)
    have hcancel (u : ℝ) : -b+(b+u) = u := by ring
    have hsub : R₀ ⊆ (fun t : ℝ => b+t) ⁻¹' R := hR
    have hprod (u : ℝ) :
        K (a+s) (b+u) * R₀.indicator (f : ℝ → ℂ) u =
          R₀.indicator (fun v => K (a+s) (b+v) * f v) u := by
      by_cases hu : u ∈ R₀
      · rw [indicator_of_mem hu, indicator_of_mem hu]
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero]
    have hgR : (g : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict R]
        fun t => R₀.indicator (f : ℝ → ℂ) (-b+t) :=
      hg.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      (∫ t in R, K (a+s) t * g t) = ∫ t in R, F t :=
        integral_congr_ae (hgR.mono fun t hu => congrArg (fun z : ℂ => K (a+s) t * z) hu)
      _ = ∫ u in (fun t : ℝ => b+t) ⁻¹' R,
          K (a+s) (b+u) * R₀.indicator (f : ℝ → ℂ) u := by
        have H := (cauchyArcTranslate_measurePreserving b).setIntegral_preimage_emb
          (measurableEmbedding_addLeft b) F R
        simpa only [F, hcancel] using H.symm
      _ = ∫ t in R₀, K (a+s) (b+t) * f t := by
        simp_rw [hprod]
        rw [setIntegral_indicator hR₀, inter_eq_right.mpr hsub]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs]

/-- Two actual finite arclength cells, in the same a+s convention as
`CauchyBoundedCurvatureArcData.translate`. -/
theorem cauchyEndpointBlock_subcells {a b L M ℓ m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : a+ℓ ≤ L) (hM : b+m ≤ M)
    {γ η w : ℝ → ℂ} {σ : ℂ} {T : CauchyArcOp}
    (hT : CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w σ T) :
    ∃ U : CauchyArcOp, ‖U‖ ≤ ‖T‖ ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 m) (fun s => γ (a+s))
        (fun t => η (b+t)) (fun t => w (b+t)) σ U := by
  have ht : MapsTo (fun s : ℝ => a+s) (Icc 0 ℓ) (Icc 0 L) :=
    fun _ h => ⟨add_nonneg ha h.1, by linarith only [h.2, hL]⟩
  have hs : MapsTo (fun t : ℝ => b+t) (Icc 0 m) (Icc 0 M) :=
    fun _ h => ⟨add_nonneg hb h.1, by linarith only [h.2, hM]⟩
  exact ⟨cauchyArcSubcellCompress a b measurableSet_Icc measurableSet_Icc T,
    cauchyArcSubcellCompress_norm_le a b measurableSet_Icc measurableSet_Icc T,
    cauchyArcSubcellCompress_physical a b measurableSet_Icc measurableSet_Icc ht hs hT⟩

end Nuttall.DeficitI
