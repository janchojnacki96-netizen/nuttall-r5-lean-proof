module

public import Nuttall.DeficitIL2KernelConvolutionCore
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory ContinuousLinearMap FourierTransform Filter Set
open scoped FourierTransform Convolution ENNReal SchwartzMap Topology

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

theorem l2Symbol_convolution_all_eq
    {k m : ℝ → ℂ}
    (hk : MemLp k 2 volume)
    (hm1 : Integrable m volume)
    (hmTop : MemLp m ⊤ volume)
    (hkm : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hk.toLp k)) ξ = m ξ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    (⇑(l2FourierMultiplier hmTop F)) =ᵐ[volume]
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E) := by

  let A : Lp E 2 (volume : Measure ℝ) →L[ℂ]
      Lp E 2 (volume : Measure ℝ) :=
    l2FourierMultiplier hmTop

  have hd : DenseRange
      (SchwartzMap.toLpCLM ℝ E 2
        (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM
      (p := 2) ENNReal.ofNat_ne_top

  obtain ⟨u, hu, hlim⟩ :=
    mem_closure_iff_seq_limit.mp (hd F)

  have hcore (n : ℕ) :
      Integrable (u n : ℝ → E) volume := by
    obtain ⟨φ, hφ⟩ := hu n
    rw [← hφ]
    change Integrable
      (⇑(φ.toLp 2 volume)) volume
    exact φ.integrable.congr
      (φ.coeFn_toLp 2 volume).symm

  have heq (n : ℕ) :
      (⇑(A (u n))) =ᵐ[volume]
        k ⋆[lsmul ℂ ℂ] (u n : ℝ → E) := by
    have hh :=
      (l2Symbol_convolution_core_eq
        hk hm1 hmTop hkm
        (hcore n) (Lp.memLp (u n))).2
    simpa only [A, Lp.toLp_coeFn] using hh

  have hA : Tendsto (fun n => A (u n))
      atTop (𝓝 (A F)) :=
    (A.continuous.tendsto F).comp hlim

  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae

  have hall : ∀ᵐ s ∂(volume : Measure ℝ),
      ∀ n : ℕ,
        (A (u n)) s =
          (k ⋆[lsmul ℂ ℂ] (u n : ℝ → E)) s :=
    ae_all_iff.2 heq

  change (⇑(A F)) =ᵐ[volume]
    k ⋆[lsmul ℂ ℂ] (F : ℝ → E)

  filter_upwards [hall, hae]
    with s hs hlimAE

  -- Actual physical convergence, via Cauchy-Schwarz.
  have hphys : Tendsto
      (fun n =>
        (k ⋆[lsmul ℂ ℂ] (u n : ℝ → E)) s)
      atTop
      (𝓝 ((k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s)) :=
    ((l2Kernel_convolution_eval_lipschitz
      (E := E) hk s).continuous.tendsto F).comp hlim

  have hphysSub : Tendsto
      (fun n => (A (u (ns n))) s)
      atTop
      (𝓝 ((k ⋆[lsmul ℂ ℂ] (F : ℝ → E)) s)) :=
    Filter.Tendsto.congr
      (fun n => (hs (ns n)).symm)
      (hphys.comp hns.tendsto_atTop)

  exact tendsto_nhds_unique hlimAE hphysSub

/-- Genuine row integrability, L² membership of the output,
and exact equality with the spectral operator. -/
theorem l2Symbol_convolution_all
    {k m : ℝ → ℂ}
    (hk : MemLp k 2 volume)
    (hm1 : Integrable m volume)
    (hmTop : MemLp m ⊤ volume)
    (hkm : ∀ᵐ ξ ∂(volume : Measure ℝ),
      (𝓕 (hk.toLp k)) ξ = m ξ)
    (F : Lp E 2 (volume : Measure ℝ)) :
    let g : ℝ → E :=
      k ⋆[lsmul ℂ ℂ] (F : ℝ → E)
    (∀ s : ℝ,
      Integrable (fun t => k (s - t) • F t) volume) ∧
      ∃ hg : MemLp g 2 volume,
        hg.toLp g = l2FourierMultiplier hmTop F := by
  dsimp only

  let g : ℝ → E :=
    k ⋆[lsmul ℂ ℂ] (F : ℝ → E)

  let A : Lp E 2 (volume : Measure ℝ) :=
    l2FourierMultiplier hmTop F

  have ha : (⇑A) =ᵐ[volume] g :=
    l2Symbol_convolution_all_eq
      hk hm1 hmTop hkm F

  have hg : MemLp g 2 volume :=
    (memLp_congr_ae ha).mp (Lp.memLp A)

  have hAg : A = hg.toLp g :=
    Lp.ext
      (Filter.EventuallyEq.trans
        ha hg.coeFn_toLp.symm)

  exact ⟨fun s =>
    l2Kernel_row_integrable hk (Lp.memLp F) s,
    hg, hAg.symm⟩

end Nuttall.DeficitI

