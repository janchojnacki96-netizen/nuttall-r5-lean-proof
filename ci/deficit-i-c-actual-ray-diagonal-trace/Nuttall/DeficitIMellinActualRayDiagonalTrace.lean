import Nuttall.DeficitIMellinActualExteriorTails
import Nuttall.DeficitICauchyRayDiagonal
import Nuttall.DeficitICauchyPiecewisePhysicalTrace

/-! Actual singular same-ray contribution to Y₂ before multiplying
by the exterior factors. The canonical padded diagonal and its
strong trace are reused, with the real D1 orientation. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.HomogeneousRow
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- The scalar amplitude, with the tangent not yet multiplied in. -/
def physicalMellinRayAmplitude (q p : ℕ) (a b d ε σ : ℝ)
    (c : Fin p → ℂ) (s : ℝ) : ℂ :=
  let w := physicalMellinTailPoint a b σ 0 s
  (kernelPolynomial c).eval w * physicalMellinExpWeight q d ε w

/-- The literal normalized same-ray contribution in positive
outward arclength, preserving the upward contour numerator I.
The approach displacement on bank τ is x=−τh for either ray. -/
def physicalMellinSameRayCauchy (q p : ℕ) (a b d ε σ τ : ℝ)
    (c : Fin p → ℂ) (h s : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ),
    cauchyArcCauchyScale 1 *
      (Complex.I / (physicalMellinTailPoint a b σ 0 t - physicalMellinTailPoint a b σ (-τ*h) s)) *
      physicalMellinRayAmplitude q p a b d ε σ c t

private theorem sign_sq_cast {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    (σ:ℂ)*(σ:ℂ)=1 := by
  rcases hσ with rfl|rfl <;> norm_num

/-- With outward tangent σI and orientation σ, the diagonal
kernel has exactly one I, and its target is the real D1 ray
approached with horizontal displacement −τh. -/
theorem physicalMellinSameRay_kernel {a b σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (τ h s t : ℝ) :
    cauchyArcPhysicalNormalKernel (physicalMellinTailPoint a b σ 0)
      (fun _ => (σ:ℂ)*Complex.I) (σ:ℂ) ((σ*τ)*h) s t =
    cauchyArcCauchyScale 1 *
      (Complex.I/(physicalMellinTailPoint a b σ 0 t-physicalMellinTailPoint a b σ (-τ*h) s)) := by
  let γ := physicalMellinTailPoint a b σ 0
  let w := physicalMellinTailPoint a b σ (-τ*h) s
  have hσ₂ := sign_sq_cast hσ
  have hShift : (((σ*τ*h:ℝ):ℂ)*Complex.I*((σ:ℂ)*Complex.I))=-(τ:ℂ)*(h:ℂ) := by
    push_cast
    calc
      ((σ:ℂ)*(τ:ℂ)*(h:ℂ))*Complex.I*((σ:ℂ)*Complex.I) =
          ((σ:ℂ)*(σ:ℂ))*((τ:ℂ)*(h:ℂ))*Complex.I^2 := by ring
      _ = _ := by rw [hσ₂,Complex.I_sq]; ring
  have hTarget : w=γ s+(((σ*τ*h:ℝ):ℂ)*Complex.I*((σ:ℂ)*Complex.I)) := by
    rw [hShift]
    unfold w γ physicalMellinTailPoint cartPoint
    push_cast
    ring
  have hDen : γ t-γ s-(((σ*τ*h:ℝ):ℂ)*Complex.I*((σ:ℂ)*Complex.I))=γ t-w := by rw [hTarget]; ring
  change cauchyArcCauchyScale (σ:ℂ)*(((σ:ℂ)*Complex.I) /
    (γ t-γ s-(((σ*τ*h:ℝ):ℂ)*Complex.I*((σ:ℂ)*Complex.I))))=cauchyArcCauchyScale 1*(Complex.I/(γ t-w))
  rw [hDen]
  let D := γ t-w
  let K := (((2*Real.pi:ℝ):ℂ)*Complex.I)⁻¹
  unfold cauchyArcCauchyScale
  simp only [div_eq_mul_inv]
  change ((σ:ℂ)*K)*(((σ:ℂ)*Complex.I)*D⁻¹)=(1*K)*(Complex.I*D⁻¹)
  calc
    _ = ((σ:ℂ)*(σ:ℂ))*K*(Complex.I*D⁻¹) := by ring
    _ = _ := by rw [hσ₂]

/-- Recover the scalar amplitude from the actual height-density:
the one source tangent I is removed before installing the
oriented padded operator. -/
theorem physicalMellinRayAmplitude_memLp_of_heightDensity
    {q p : ℕ} {a b d ε σ : ℝ} {χ : ℝ→ℝ} (hb : 0≤b) (hσ : σ=1 ∨ σ= -1)
    (c : Fin p → ℂ)
    (hg : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (σ*(b+s))) 2 (volume.restrict (Ioi (0:ℝ)))) :
    MemLp (physicalMellinRayAmplitude q p a b d ε σ c) 2 (volume.restrict (Ioi (0:ℝ))) := by
  have hM := hg.const_mul (-Complex.I)
  apply (memLp_congr_ae ?_).mp hM
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
  let y := σ*(b+s)
  have hyAbs : |y|=b+s := by
    have H := physicalMellinTailPoint_abs_im (a:=a) (x:=0) hb (mem_Ioi.mp hs).le hσ
    simpa only [physicalMellinTailPoint,cartPoint_im,y] using H
  have hy : y∉Ioo (-b) b := by
    intro h
    have H : |y|≤b := abs_le.mpr ⟨h.1.le,h.2.le⟩
    rw [hyAbs] at H
    linarith only [H,mem_Ioi.mp hs]
  change (-Complex.I)*physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
    (physicalMellinExpWeight q d ε) y=physicalMellinRayAmplitude q p a b d ε σ c s
  unfold physicalMellinRayAmplitude physicalMomentDensity
  rw [show physicalMomentPoint a b χ y=cartPoint a y by simp only [physicalMomentPoint,hy,if_false],
    show physicalMomentTangent b (deriv χ) y=Complex.I by simp only [physicalMomentTangent,hy,if_false],
    show physicalMellinTailPoint a b σ 0 s=cartPoint a y by simp [physicalMellinTailPoint,y]]
  linear_combination
    -((kernelPolynomial c).eval (cartPoint a y)*physicalMellinExpWeight q d ε (cartPoint a y))*Complex.I_sq

/-- One measurable canonical same-ray trace and one sequence of
normal approach to the selected bank. This is the actual singular
ray block of Y₂, not yet the sum of all three source pieces. -/
theorem physicalMellinSameRayCauchy_ae_normal_sequence
    {q p : ℕ} {a b d ε σ τ : ℝ} {χ : ℝ→ℝ} (hb : 0≤b)
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) (c : Fin p → ℂ)
    (hg : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (σ*(b+s))) 2 (volume.restrict (Ioi (0:ℝ)))) :
    ∃ v : CauchyArcL2, ∃ h : ℕ→ℝ,
      Tendsto h atTop (𝓝[>] (0:ℝ)) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        Tendsto (fun n => physicalMellinSameRayCauchy q p a b d ε σ τ c (h n) s)
          atTop (𝓝 (v s)) := by
  let S := Ioi (0:ℝ)
  let A := physicalMellinRayAmplitude q p a b d ε σ c
  let γ := physicalMellinTailPoint a b σ 0
  let K := physicalMellinSameRayCauchy q p a b d ε σ τ c
  have hA : MemLp A 2 (volume.restrict S) :=
    physicalMellinRayAmplitude_memLp_of_heightDensity hb hσ c hg
  let f : CauchyArcL2 := cauchyRayExtend (hA.toLp A)
  have hf : (f : ℝ→ℂ)=ᵐ[volume.restrict S] A := by
    filter_upwards [ae_restrict_of_ae (cauchyRayExtend_ae (hA.toLp A)),hA.coeFn_toLp,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs hA' hsS
    rw [show f s=S.indicator (hA.toLp A) s from hs,Set.indicator_of_mem hsS,hA']
  have hσ₀ : (σ:ℂ)≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have hu : (σ:ℂ)*Complex.I≠0 := mul_ne_zero hσ₀ Complex.I_ne_zero
  have hγ (s t : ℝ) : γ t-γ s=((t-s:ℝ):ℂ)*((σ:ℂ)*Complex.I) := by
    unfold γ physicalMellinTailPoint cartPoint
    push_cast
    ring
  let D (h : ℝ) := cauchyRayOrientedDiagonalPadded σ τ h f
  let B (h : ℝ) := S.indicator (K h)
  have hd : ∀ᶠ h in 𝓝[>] (0:ℝ), (D h : ℝ→ℂ)=ᵐ[volume] B h := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with h hh
    have hD := (cauchyRayOrientedDiagonalPadded_physical hu hγ (mem_Ioi.mp hh) hσ hτ f).2
    apply hD.trans
    apply Filter.Eventually.of_forall
    intro s
    by_cases hs : s∈S
    · rw [show B h s=S.indicator (K h) s from rfl,
        Set.indicator_of_mem hs,Set.indicator_of_mem hs]
      unfold K physicalMellinSameRayCauchy
      apply integral_congr_ae
      filter_upwards [hf] with t ht
      rw [physicalMellinSameRay_kernel hσ,ht]
    · rw [show B h s=S.indicator (K h) s from rfl,
        Set.indicator_of_notMem hs,Set.indicator_of_notMem hs]
  obtain ⟨h,hh,hLim⟩ := cauchyStrongTrace_ae_approach D B (D 0)
    (cauchyRayOrientedDiagonalPadded_strongLimit σ τ f) hd
  refine ⟨D 0,h,hh,?_⟩
  filter_upwards [ae_restrict_of_ae hLim,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs hsS
  apply hs.congr'
  exact Filter.Eventually.of_forall fun n => Set.indicator_of_mem hsS _

end

#print axioms Nuttall.DeficitI.physicalMellinSameRay_kernel
#print axioms Nuttall.DeficitI.physicalMellinRayAmplitude_memLp_of_heightDensity
#print axioms Nuttall.DeficitI.physicalMellinSameRayCauchy_ae_normal_sequence

end Nuttall.DeficitI
