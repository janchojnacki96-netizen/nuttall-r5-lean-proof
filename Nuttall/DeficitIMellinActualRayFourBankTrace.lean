import Nuttall.DeficitICauchyFiniteCommonSequence
import Nuttall.DeficitIMellinActualY2RayTraceMeasurable

/-! Both rays and both banks use one shared positive sequence.
This is the signed singular same-ray scalar term. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- True is +1 (upper ray or west bank), false is −1. -/
def physicalMellinBankSign (x : Bool) : ℝ := if x then 1 else -1

private theorem physicalMellinBankSign_cases (x : Bool) :
    physicalMellinBankSign x=1 ∨ physicalMellinBankSign x= -1 := by
  cases x <;> simp [physicalMellinBankSign]

/-- The already signed physical kernel on the given padded input. -/
private theorem physicalMellinPaddedDiagonal_ae
    {q p : ℕ} {a b d ε σ τ h : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) (hh : 0<h)
    (c : Fin p → ℂ) (f : CauchyArcL2)
    (hf : (f : ℝ → ℂ)=ᵐ[volume.restrict (Ioi (0:ℝ))]
      physicalMellinRayAmplitude q p a b d ε σ c) :
    (cauchyRayOrientedDiagonalPadded σ τ h f : ℝ → ℂ) =ᵐ[volume]
      (Ioi (0:ℝ)).indicator (physicalMellinSameRayCauchy q p a b d ε σ τ c h) := by
  let γ := physicalMellinTailPoint a b σ 0
  have hσ₀ : (σ:ℂ)≠0 := by rcases hσ with rfl|rfl <;> norm_num
  have hu : (σ:ℂ)*Complex.I≠0 := mul_ne_zero hσ₀ Complex.I_ne_zero
  have hγ (s t : ℝ) : γ t-γ s=((t-s:ℝ):ℂ)*((σ:ℂ)*Complex.I) := by
    unfold γ physicalMellinTailPoint cartPoint
    push_cast
    ring
  have H := (cauchyRayOrientedDiagonalPadded_physical hu hγ hh hσ hτ f).2
  apply H.trans
  apply Filter.Eventually.of_forall
  intro s
  by_cases hs : s∈Ioi (0:ℝ)
  · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
    unfold physicalMellinSameRayCauchy
    apply integral_congr_ae
    filter_upwards [hf] with t ht
    rw [physicalMellinSameRay_kernel hσ,ht]
  · rw [Set.indicator_of_notMem hs,Set.indicator_of_notMem hs]

/-- The singular same-ray term needs only the physical height-density
in L² on each complete vertical ray. The fixed positive sequence
works for both actual signs and both banks. No circle radius, tail
exposure, or off-ray analytic term is used here. -/
theorem actual_mellin_sameRay_fourBank_sequence_and_jump_of_height_memLp
    {q p : ℕ} {a b d ε : ℝ} {χ : ℝ→ℝ} (c : Fin p → ℂ) (hb : 0≤b)
    (hRaw : ∀ i : Bool, MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (physicalMellinBankSign i*(b+s)))
      2 (volume.restrict (Ioi (0:ℝ)))) :
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ,
      Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        (∀ i j : Bool,
          Tendsto (fun n => physicalMellinSameRayCauchy q p a b d ε
            (physicalMellinBankSign i) (physicalMellinBankSign j) c (k n) s)
            atTop (𝓝 (v i j s))) ∧
        (∀ i : Bool, v i true s-v i false s=
          physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c s) := by
  let S := Ioi (0:ℝ)
  let A (i : Bool) := physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c
  have hAmp (i : Bool) : MemLp (A i) 2 (volume.restrict S) :=
    physicalMellinRayAmplitude_memLp_of_heightDensity hb (physicalMellinBankSign_cases i) c (hRaw i)
  let f (i : Bool) : CauchyArcL2 := cauchyRayExtend ((hAmp i).toLp (A i))
  have hf (i : Bool) : (f i : ℝ → ℂ)=ᵐ[volume.restrict S] A i := by
    filter_upwards [ae_restrict_of_ae (cauchyRayExtend_ae ((hAmp i).toLp (A i))),
      (hAmp i).coeFn_toLp,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs hA hsS
    rw [show f i s=S.indicator ((hAmp i).toLp (A i)) s from hs,Set.indicator_of_mem hsS,hA]
  have hfSupp (i : Bool) : ∀ᵐ s ∂(volume : Measure ℝ), s∉S → f i s=0 := by
    filter_upwards [cauchyRayExtend_ae ((hAmp i).toLp (A i))] with s hs hout
    rw [show f i s=S.indicator ((hAmp i).toLp (A i)) s from hs,Set.indicator_of_notMem hout]
  let D (i : Bool × Bool) (h : ℝ) :=
    cauchyRayOrientedDiagonalPadded (physicalMellinBankSign i.1) (physicalMellinBankSign i.2) h (f i.1)
  let K (i : Bool × Bool) (h : ℝ) := physicalMellinSameRayCauchy q p a b d ε
    (physicalMellinBankSign i.1) (physicalMellinBankSign i.2) c h
  let B (i : Bool × Bool) (h : ℝ) := S.indicator (K i h)
  let v (i : Bool × Bool) := D i 0
  have hD (i : Bool × Bool) : Tendsto (D i) (𝓝[>] (0:ℝ)) (𝓝 (v i)) :=
    cauchyRayOrientedDiagonalPadded_strongLimit _ _ (f i.1)
  have hB (i : Bool × Bool) : ∀ᶠ h in 𝓝[>] (0:ℝ), (D i h : ℝ → ℂ)=ᵐ[volume] B i h := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with h hh
    exact physicalMellinPaddedDiagonal_ae (physicalMellinBankSign_cases i.1)
      (physicalMellinBankSign_cases i.2) (mem_Ioi.mp hh) c (f i.1) (hf i.1)
  obtain ⟨a₀,ha₀,_⟩ := cauchyStrongTrace_ae_approach
    (D (true,true)) (B (true,true)) (v (true,true)) (hD (true,true)) (hB (true,true))
  obtain ⟨j,hj,hBoth⟩ := cauchyStrongTrace_finset_ae_refinement
    (Finset.univ : Finset (Bool × Bool)) D B v hD hB a₀ ha₀
  have hJump (i : Bool) : ∀ᵐ s ∂(volume.restrict S), v (i,true) s-v (i,false) s=A i s := by
    have H := cauchyRayOrientedDiagonalPadded_jump_supported (physicalMellinBankSign_cases i)
      (f i) (hfSupp i)
    rw [ContinuousLinearMap.sub_apply] at H
    have Hv : v (i,true)-v (i,false)=f i := by simpa [v,D,physicalMellinBankSign] using H
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (v (i,true)) (v (i,false))),hf i] with s hs hfs
    change (v (i,true)-v (i,false)) s = v (i,true) s-v (i,false) s at hs
    rw [Hv,hfs] at hs
    exact hs.symm
  have hJAll : ∀ᵐ s ∂(volume.restrict S), ∀ i, v (i,true) s-v (i,false) s=A i s :=
    ae_all_iff.2 hJump
  refine ⟨fun i j => v (i,j),fun n => a₀ (j n),ha₀.comp hj,?_⟩
  filter_upwards [ae_restrict_of_ae hBoth,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))),hJAll] with s hN hs hJ
  refine ⟨?_,hJ⟩
  intro i k
  have H := hN (i,k) (Finset.mem_univ _)
  apply H.congr'
  exact Filter.Eventually.of_forall fun n => Set.indicator_of_mem hs _

/-- Common positive sequence realizing all four canonical
diagonal traces. West minus east is Pω, not iPω, on each ray.
This is a sequential a.e. statement, not a nontangential one. -/
theorem actual_mellin_sameRay_fourBank_sequence_and_jump
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b δ Kmax M : ℝ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (hb : 0≤b) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ,
      Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        (∀ i j : Bool,
          Tendsto (fun n => physicalMellinSameRayCauchy q p a b d ε
            (physicalMellinBankSign i) (physicalMellinBankSign j) c (k n) s)
            atTop (𝓝 (v i j s))) ∧
        (∀ i : Bool, v i true s-v i false s=
          physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c s) := by
  intro ε d ρ HT
  have hRaw (i : Bool) : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (physicalMellinBankSign i*(b+s))) 2 (volume.restrict (Ioi (0:ℝ))) := by
    simpa only [pow_zero,one_mul] using
      actual_mellin_whole_vertical_ray_density_memLp (a:=a) (b:=b) (δ:=δ) (Kmax:=Kmax) (M:=M)
        (χ:=χ) hq t hX c 0 hb (physicalMellinBankSign_cases i) HT
  exact actual_mellin_sameRay_fourBank_sequence_and_jump_of_height_memLp (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε)
    (χ:=χ) c hb hRaw

end

#print axioms Nuttall.DeficitI.actual_mellin_sameRay_fourBank_sequence_and_jump_of_height_memLp
#print axioms Nuttall.DeficitI.actual_mellin_sameRay_fourBank_sequence_and_jump

end Nuttall.DeficitI
