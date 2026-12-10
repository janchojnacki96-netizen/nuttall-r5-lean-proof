import Nuttall.DeficitICauchyParameterTransport
import Nuttall.DeficitICauchyCircleRayGeometry

/-!
# Physical diagonal traces on a straight semi-infinite ray

The operator is the compression of the already verified whole-line
Cauchy multiplier to the positive arclength half-line. Rotation cancels
from the actual kernel. The normal side can be measured relative to
the outward parameter or relative to the *oriented* tangent; in the
latter convention the left-minus-right jump is identity in both
physical orientations.
-/

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Convolution Topology

namespace Nuttall.DeficitI

abbrev CauchyRayDiagOp := CauchyPositiveL2 →L[ℂ] CauchyPositiveL2

def cauchyRayRestrict : CauchyArcL2 →L[ℂ] CauchyPositiveL2 :=
  cauchyLpRestrict volume (Ioi 0)

def cauchyRayExtend : CauchyPositiveL2 →L[ℂ] CauchyArcL2 :=
  (cauchyLpZeroExtend volume (measurableSet_Ioi (a := (0 : ℝ)))).toContinuousLinearMap

theorem cauchyRayRestrict_extend (f : CauchyPositiveL2) :
    cauchyRayRestrict (cauchyRayExtend f) = f :=
  cauchyLpRestrict_zeroExtend measurableSet_Ioi f

theorem cauchyRayRestrict_ae (f : CauchyArcL2) :
    (cauchyRayRestrict f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] f :=
  cauchyLpRestrict_ae _ f

theorem cauchyRayExtend_ae (f : CauchyPositiveL2) :
    (cauchyRayExtend f : ℝ → ℂ) =ᵐ[volume] (Ioi 0).indicator f :=
  cauchyLpZeroExtend_ae measurableSet_Ioi f

theorem cauchyRayRestrict_norm_apply_le (f : CauchyArcL2) :
    ‖cauchyRayRestrict f‖ ≤ ‖f‖ := cauchyLpRestrict_norm_apply_le _ f

theorem cauchyRayExtend_norm (f : CauchyPositiveL2) : ‖cauchyRayExtend f‖ = ‖f‖ :=
  (cauchyLpZeroExtend volume (measurableSet_Ioi (a := (0 : ℝ)))).norm_map f

def cauchyRayCompress (T : CauchyArcOp) : CauchyRayDiagOp :=
  cauchyRayRestrict.comp (T.comp cauchyRayExtend)

theorem cauchyRayCompress_norm_le (T : CauchyArcOp) :
    ‖cauchyRayCompress T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  change ‖cauchyRayRestrict (T (cauchyRayExtend f))‖ ≤ ‖T‖ * ‖f‖
  rw [← cauchyRayExtend_norm f]
  exact (cauchyRayRestrict_norm_apply_le _).trans (ContinuousLinearMap.le_opNorm _ _)

@[simp] theorem cauchyRayCompress_sub (T U : CauchyArcOp) :
    cauchyRayCompress (T-U) = cauchyRayCompress T - cauchyRayCompress U := by
  simp only [cauchyRayCompress,sub_comp,comp_sub]

@[simp] theorem cauchyRayCompress_smul (c : ℂ) (T : CauchyArcOp) :
    cauchyRayCompress (c • T) = c • cauchyRayCompress T := by
  simp only [cauchyRayCompress,smul_comp,comp_smul]

@[simp] theorem cauchyRayCompress_id :
    cauchyRayCompress (ContinuousLinearMap.id ℂ CauchyArcL2) =
      ContinuousLinearMap.id ℂ CauchyPositiveL2 := by
  apply ContinuousLinearMap.ext
  exact cauchyRayRestrict_extend

/-- Sides τ=±1 in the outward-coordinate convention. The ray location
and unit direction cancel out of the flat multiplier. -/
def cauchyRayDiagonal (σ : ℂ) (τ h : ℝ) : CauchyRayDiagOp :=
  cauchyRayCompress (cauchyNormalOperator h (σ * (τ : ℂ)) σ)

theorem cauchyRayDiagonal_norm_le (σ : ℂ) (τ h : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    ‖cauchyRayDiagonal σ τ h‖ ≤ ‖σ‖ := by
  apply (cauchyRayCompress_norm_le _).trans
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cauchyNormal_full_operator_norm_le h σ τ hτ)

theorem cauchyRayDiagonal_strongLimit (σ : ℂ) (τ : ℝ) (f : CauchyPositiveL2) :
    Tendsto (fun h => cauchyRayDiagonal σ τ h f) (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyRayDiagonal σ τ 0 f)) :=
  (cauchyRayRestrict.continuous.tendsto _).comp (cauchyNormal_full_strongLimit σ τ (cauchyRayExtend f))

/-- The outward-coordinate jump carries the orientation multiplier. -/
theorem cauchyRayDiagonal_jump (σ : ℂ) :
    cauchyRayDiagonal σ 1 0 - cauchyRayDiagonal σ (-1) 0 =
      σ • ContinuousLinearMap.id ℂ CauchyPositiveL2 := by
  simp only [cauchyRayDiagonal,Complex.ofReal_one,mul_one,Complex.ofReal_neg,mul_neg,
    ← cauchyRayCompress_sub,cauchyNormalBoundary_jump,cauchyRayCompress_smul,cauchyRayCompress_id]

/-- Express the same physical ray trace with the normal measured relative
to the *oriented* tangent εu, rather than the outward arclength derivative u. -/
def cauchyRayOrientedDiagonal (ε τ h : ℝ) : CauchyRayDiagOp :=
  cauchyRayDiagonal (ε : ℂ) (ε*τ) h

theorem cauchyRayOrientedDiagonal_norm_le {ε τ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hτ : τ = 1 ∨ τ = -1) (h : ℝ) : ‖cauchyRayOrientedDiagonal ε τ h‖ ≤ 1 := by
  have hs : ε*τ = 1 ∨ ε*τ = -1 := by
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  have hs' : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  exact (cauchyRayDiagonal_norm_le _ _ _ hs).trans_eq hs'

theorem cauchyRayOrientedDiagonal_strongLimit (ε τ : ℝ) (f : CauchyPositiveL2) :
    Tendsto (fun h => cauchyRayOrientedDiagonal ε τ h f) (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyRayOrientedDiagonal ε τ 0 f)) :=
  cauchyRayDiagonal_strongLimit (ε : ℂ) (ε*τ) f

/-- Left-minus-right is the identity relative to either oriented tangent:
for ε=-1 the two outward-coordinate limits exchange places. -/
theorem cauchyRayOrientedDiagonal_jump {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    cauchyRayOrientedDiagonal ε 1 0 - cauchyRayOrientedDiagonal ε (-1) 0 =
      ContinuousLinearMap.id ℂ CauchyPositiveL2 := by
  rcases hε with rfl | rfl
  · simpa only [cauchyRayOrientedDiagonal,Complex.ofReal_one,one_mul,one_smul] using
      cauchyRayDiagonal_jump (1 : ℂ)
  · have H0 := cauchyRayDiagonal_jump (-1 : ℂ)
    have hneg : (-1 : ℂ) • (ContinuousLinearMap.id ℂ CauchyPositiveL2) =
        -(ContinuousLinearMap.id ℂ CauchyPositiveL2) := by
      apply ContinuousLinearMap.ext
      intro f
      change (-1 : ℂ) • f = -f
      exact neg_one_smul ℂ f
    rw [hneg] at H0
    have H := congrArg (fun A : CauchyRayDiagOp => -A) H0
    simpa only [cauchyRayOrientedDiagonal,Complex.ofReal_neg,Complex.ofReal_one,
      mul_one,neg_mul,one_mul,neg_neg,neg_sub] using H


/-- Normalized flat kernel expressed in source/target arclength coordinates. -/
def cauchyRayFlatKernel (σ : ℂ) (d s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ * (((t-s : ℝ) : ℂ) - (d : ℂ)*Complex.I)⁻¹

/-- Only translate the public full-line convolution's output to an a.e.
representative, without constructing another singular kernel limit. -/
private theorem cauchyRayFlat_fullLine_physical
    {h : ℝ} (hh : 0 < h) (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (f : CauchyArcL2) :
    (∀ s : ℝ, Integrable (fun t => cauchyRayFlatKernel σ (τ*h) s t * f t) volume) ∧
    (cauchyNormalOperator h (σ * (τ : ℂ)) σ f : ℝ → ℂ) =ᵐ[volume] fun s =>
      ∫ t, cauchyRayFlatKernel σ (τ*h) s t * f t := by
  let k : ℝ → ℂ := fun x => cauchyArcCauchyScale σ *
    (-(x : ℂ) - ((τ*h : ℝ) : ℂ)*Complex.I)⁻¹
  have he (s t : ℝ) : k (s-t) = cauchyRayFlatKernel σ (τ*h) s t := by
    have hc : -((↑(s-t)) : ℂ) = (↑(t-s) : ℂ) := by push_cast; ring
    simp only [k,cauchyRayFlatKernel,hc]
  obtain ⟨hi,g,hg⟩ := cauchyNormal_full_physical hh σ τ hτ f
  refine ⟨fun s => ?_,?_⟩
  · have H : Integrable (fun t => k (s-t) • f t) volume := hi s
    simpa only [he,smul_eq_mul] using H
  · rw [← hg]
    filter_upwards [g.coeFn_toLp] with s hs
    rw [hs,convolution_eq_swap]
    simp only [lsmul_apply,smul_eq_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun t => congrArg (fun z => z*f t) (he s t)

/-- The off-axis row exists on the half-line for every target parameter
and agrees a.e. with the compressed flat Cauchy operator. -/
theorem cauchyRayDiagonal_flat_physical
    {h : ℝ} (hh : 0 < h) (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    (f : CauchyPositiveL2) :
    (∀ s : ℝ, Integrable (fun t => cauchyRayFlatKernel σ (τ*h) s t * f t) cauchyRayMeasure) ∧
    (cauchyRayDiagonal σ τ h f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s =>
      ∫ t, cauchyRayFlatKernel σ (τ*h) s t * f t ∂cauchyRayMeasure := by
  let g := cauchyRayExtend f
  let F : CauchyArcL2 := cauchyNormalOperator h (σ * (τ : ℂ)) σ g
  let K := cauchyRayFlatKernel σ (τ*h)
  have hfull := cauchyRayFlat_fullLine_physical hh σ τ hτ g
  have he (s : ℝ) : (fun t => K s t * g t) =ᵐ[volume]
      (Ioi 0).indicator (fun t => K s t * f t) := by
    filter_upwards [cauchyRayExtend_ae f] with t hp
    change K s t * g t = (Ioi 0).indicator (fun x => K s x * f x) t
    change g t = (Ioi 0).indicator (f : ℝ → ℂ) t at hp
    rw [hp]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,mul_zero]
  have hi (s : ℝ) : Integrable ((Ioi 0).indicator (fun t => K s t * f t)) volume :=
    (hfull.1 s).congr (he s)
  have hr (s : ℝ) : (∫ t, K s t * g t) = ∫ t, K s t * f t ∂cauchyRayMeasure := by
    rw [integral_congr_ae (he s), integral_indicator measurableSet_Ioi]
    rfl
  refine ⟨fun s => (integrable_indicator_iff measurableSet_Ioi).1 (hi s),?_⟩
  exact (cauchyRayRestrict_ae F).trans ((hfull.2.filter_mono
    (ae_mono (Measure.restrict_le_self (s := Ioi (0 : ℝ))))).trans (ae_of_all _ hr))

/-- Rotation and translation cancel in the normalized Cauchy quotient.
The equality is algebraic; off-axis integrability is a separate theorem. -/
theorem cauchyRayPhysicalNormalKernel_eq_flat
    {γ : ℝ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hγ : ∀ s t, γ t - γ s = ((t-s : ℝ) : ℂ)*u) (σ : ℂ) (d s t : ℝ) :
    cauchyArcPhysicalNormalKernel γ (fun _ => u) σ d s t = cauchyRayFlatKernel σ d s t := by
  unfold cauchyArcPhysicalNormalKernel cauchyRayFlatKernel
  rw [hγ,← sub_mul]
  congr 1
  simpa only [one_mul,one_div] using
    (mul_div_mul_right (1 : ℂ) (((t-s : ℝ) : ℂ)-(d : ℂ)*Complex.I) hu)

/-- Off-axis identification for left and right limits measured relative
to either physical orientation of the ray. -/
theorem cauchyRayOrientedDiagonal_physical
    {γ : ℝ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hγ : ∀ s t, γ t - γ s = ((t-s : ℝ) : ℂ)*u)
    {h ε τ : ℝ} (hh : 0 < h) (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1)
    (f : CauchyPositiveL2) :
    (∀ s : ℝ, Integrable (fun t =>
      cauchyArcPhysicalNormalKernel γ (fun _ => u) (ε : ℂ) ((ε*τ)*h) s t * f t) cauchyRayMeasure) ∧
    (cauchyRayOrientedDiagonal ε τ h f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s => ∫ t,
      cauchyArcPhysicalNormalKernel γ (fun _ => u) (ε : ℂ) ((ε*τ)*h) s t * f t ∂cauchyRayMeasure := by
  have hs : ε*τ = 1 ∨ ε*τ = -1 := by
    rcases hε with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  simpa only [cauchyRayPhysicalNormalKernel_eq_flat hu hγ,cauchyRayOrientedDiagonal] using
    cauchyRayDiagonal_flat_physical hh (ε : ℂ) (ε*τ) hs f

/-- The different physical vertical directions in the manuscript satisfy
the same affine-arclength identity. -/
theorem cauchyCircleOutRay_sub (z u : ℂ) (ρ s t : ℝ) :
    cauchyCircleOutRay z u ρ t - cauchyCircleOutRay z u ρ s = ((t-s : ℝ) : ℂ)*u := by
  unfold cauchyCircleOutRay
  push_cast
  ring

theorem cauchyD8UpperRayDiagonal_physical (a b ρ : ℝ) {h ε τ : ℝ}
    (hh : 0 < h) (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (f : CauchyPositiveL2) :
    (∀ s : ℝ, Integrable (fun t => cauchyArcPhysicalNormalKernel (cauchyD8UpperOutRay a b ρ)
      (fun _ => Complex.I) (ε : ℂ) ((ε*τ)*h) s t * f t) cauchyRayMeasure) ∧
    (cauchyRayOrientedDiagonal ε τ h f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s => ∫ t,
      cauchyArcPhysicalNormalKernel (cauchyD8UpperOutRay a b ρ) (fun _ => Complex.I)
        (ε : ℂ) ((ε*τ)*h) s t * f t ∂cauchyRayMeasure :=
  cauchyRayOrientedDiagonal_physical Complex.I_ne_zero
    (cauchyCircleOutRay_sub (cauchyD8CircleCenter a b) Complex.I ρ) hh hε hτ f

theorem cauchyD8LowerRayDiagonal_physical (a b ρ : ℝ) {h ε τ : ℝ}
    (hh : 0 < h) (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1) (f : CauchyPositiveL2) :
    (∀ s : ℝ, Integrable (fun t => cauchyArcPhysicalNormalKernel (cauchyD8LowerOutRay a b ρ)
      (fun _ => -Complex.I) (ε : ℂ) ((ε*τ)*h) s t * f t) cauchyRayMeasure) ∧
    (cauchyRayOrientedDiagonal ε τ h f : ℝ → ℂ) =ᵐ[cauchyRayMeasure] fun s => ∫ t,
      cauchyArcPhysicalNormalKernel (cauchyD8LowerOutRay a b ρ) (fun _ => -Complex.I)
        (ε : ℂ) ((ε*τ)*h) s t * f t ∂cauchyRayMeasure :=
  cauchyRayOrientedDiagonal_physical (neg_ne_zero.mpr Complex.I_ne_zero)
    (cauchyCircleOutRay_sub (cauchyD8CircleCenter a (-b)) (-Complex.I) ρ) hh hε hτ f


/-- Same diagonal block on the common padded full-line space used by
finite contour assembly. -/
def cauchyRayOrientedDiagonalPadded (ε τ h : ℝ) : CauchyArcOp :=
  cauchyPositiveBlockToFullLine (cauchyRayOrientedDiagonal ε τ h)

theorem cauchyRayOrientedDiagonalPadded_norm_le {ε τ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hτ : τ = 1 ∨ τ = -1) (h : ℝ) : ‖cauchyRayOrientedDiagonalPadded ε τ h‖ ≤ 1 :=
  (cauchyPositiveBlockToFullLine_norm _).trans_le (cauchyRayOrientedDiagonal_norm_le hε hτ h)

theorem cauchyRayOrientedDiagonalPadded_strongLimit (ε τ : ℝ) (f : CauchyArcL2) :
    Tendsto (fun h => cauchyRayOrientedDiagonalPadded ε τ h f) (𝓝[>] (0 : ℝ))
      (𝓝 (cauchyRayOrientedDiagonalPadded ε τ 0 f)) :=
  cauchyPositiveBlockToFullLine_strongLimit _ _ (cauchyRayOrientedDiagonal_strongLimit ε τ) f

/-- On the artificial full line the jump is precisely the positive-ray
support projection, not the identity on the invisible negative half-line. -/
theorem cauchyRayOrientedDiagonalPadded_jump {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    cauchyRayOrientedDiagonalPadded ε 1 0 - cauchyRayOrientedDiagonalPadded ε (-1) 0 =
      cauchyLpSupportProjection (volume : Measure ℝ) (measurableSet_Ioi (a := 0)) := by
  apply ContinuousLinearMap.ext
  intro f
  change cauchyRayExtend (cauchyRayOrientedDiagonal ε 1 0 (cauchyRayRestrict f)) -
    cauchyRayExtend (cauchyRayOrientedDiagonal ε (-1) 0 (cauchyRayRestrict f)) =
      cauchyRayExtend (cauchyRayRestrict f)
  rw [← map_sub]
  exact congrArg cauchyRayExtend (DFunLike.congr_fun (cauchyRayOrientedDiagonal_jump hε)
    (cauchyRayRestrict f))

theorem cauchyRayOrientedDiagonalPadded_jump_supported {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (f : CauchyArcL2) (hf : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ Ioi 0 → f s = 0) :
    (cauchyRayOrientedDiagonalPadded ε 1 0 - cauchyRayOrientedDiagonalPadded ε (-1) 0) f = f := by
  rw [cauchyRayOrientedDiagonalPadded_jump hε]
  apply Lp.ext
  filter_upwards [cauchyLpSupportProjection_ae measurableSet_Ioi f,hf] with s hp hfs
  change cauchyLpSupportProjection volume measurableSet_Ioi f s = f s
  rw [hp]
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · exact indicator_of_mem hs _
  · rw [indicator_of_notMem hs,hfs hs]

/-- The diagonal block in the contour matrix is the actual physical ray
integral, zero-extended off its positive target arclength interval. -/
theorem cauchyRayOrientedDiagonalPadded_physical
    {γ : ℝ → ℂ} {u : ℂ} (hu : u ≠ 0)
    (hγ : ∀ s t, γ t - γ s = ((t-s : ℝ) : ℂ)*u)
    {h ε τ : ℝ} (hh : 0 < h) (hε : ε = 1 ∨ ε = -1) (hτ : τ = 1 ∨ τ = -1)
    (f : CauchyArcL2) :
    (∀ s : ℝ, IntegrableOn (fun t =>
      cauchyArcPhysicalNormalKernel γ (fun _ => u) (ε : ℂ) ((ε*τ)*h) s t * f t) (Ioi 0) volume) ∧
    (cauchyRayOrientedDiagonalPadded ε τ h f : ℝ → ℂ) =ᵐ[volume]
      (Ioi 0).indicator (fun s => ∫ t in Ioi 0,
        cauchyArcPhysicalNormalKernel γ (fun _ => u) (ε : ℂ) ((ε*τ)*h) s t * f t) := by
  have H := cauchyRayOrientedDiagonal_physical hu hγ hh hε hτ (cauchyRayRestrict f)
  refine ⟨fun s => (H.1 s).congr ((cauchyRayRestrict_ae f).mono fun t ht => ?_),?_⟩
  · exact congrArg (fun x : ℂ => cauchyArcPhysicalNormalKernel γ (fun _ => u)
      (ε : ℂ) ((ε*τ)*h) s t*x) ht
  · exact cauchyPositiveBlockToFullLine_ae_integral
      (K := fun z => cauchyArcPhysicalNormalKernel γ (fun _ => u) (ε : ℂ) ((ε*τ)*h) z.1 z.2)
      (fun x => (cauchyRayOrientedDiagonal_physical hu hγ hh hε hτ x).2) f

end Nuttall.DeficitI
