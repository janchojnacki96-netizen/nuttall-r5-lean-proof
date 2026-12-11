import Nuttall.DeficitICauchyWholeArcNormalBound

/-! Actual off-axis physical rows of the bounded whole diagonal.
The public zero-curvature interval operator supplies the flat part. -/

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

variable {γ v : ℝ → ℂ} {Λ L : ℝ}

theorem d8WholeArc_remainder_integrable_mul
    (D : CauchyWholeArcTangentData γ v Λ L) (h s : ℝ) (f : CauchyArcL2) :
    Integrable (fun t => cauchyArcRemainderKernel γ v L h (s,t) * f t) volume := by
  have hm := d8WholeArc_remainder_measurable D h
  have hr : MemLp (fun t : ℝ => cauchyArcRemainderKernel γ v L h (s,t)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2
        (d8WholeArc_remainder_row_sq D h s).1
  exact hr.integrable_mul (Lp.memLp f)

private theorem d8WholeArc_remainder_integral_on
    (h s : ℝ) (f : CauchyArcL2) :
    (∫ t, cauchyArcRemainderKernel γ v L h (s,t) * f t) =
      ∫ t in Icc 0 L, cauchyArcRemainderKernel γ v L h (s,t) * f t := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    by_cases ht : t ∈ Icc 0 L
    · rw [indicator_of_mem ht]
    · have hz : (s,t) ∉ cauchyArcSupport L := fun hst => ht hst.2.1
      simp only [indicator_of_notMem ht, cauchyArcRemainderKernel, indicator_of_notMem hz,
        zero_mul]

/-- Combine the straight physical row and the genuinely regular
difference on the same support. This also proves row integrability
at every target point of the interval. -/
theorem d8WholeArc_physical_row
    (D : CauchyWholeArcTangentData γ v Λ L) {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1)
    {s : ℝ} (hs : s ∈ Icc 0 L) (f : CauchyArcL2) :
    IntegrableOn (fun t => cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t)
        (Icc 0 L) volume ∧
    (∫ t in Icc 0 L,
        cauchyArcPhysicalNormalKernel (fun x : ℝ => (x:ℂ)) (fun _ => (1:ℂ)) σ (τ*h) s t * f t)
      + cauchyArcCauchyScale σ * (∫ t, cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t)
      = ∫ t in Icc 0 L, cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t := by
  let S := Icc 0 L
  let F (t : ℝ) :=
    cauchyArcPhysicalNormalKernel (fun x : ℝ => (x:ℂ)) (fun _ => (1:ℂ)) σ (τ*h) s t * f t
  let R (t : ℝ) :=
    cauchyArcCauchyScale σ * (cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t)
  have hf : IntegrableOn F S volume :=
    cauchyArcPhysicalNormalKernel_integrableOn (d8FlatArcData D.length_nonneg) hh σ τ hτ hs f
  have hr : IntegrableOn R S volume :=
    ((d8WholeArc_remainder_integrable_mul D (τ*h) s f).const_mul _).integrableOn
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ s := by
    rw [ae_iff]
    simp
  have hn' : ∀ᵐ t : ℝ ∂volume.restrict S, t ≠ s :=
    ae_mono Measure.restrict_le_self hn
  have he : (fun t => F t + R t) =ᵐ[volume.restrict S]
      fun t => cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t := by
    filter_upwards [ae_restrict_mem (s := S) measurableSet_Icc, hn'] with t ht hne
    have hz : (s,t) ∈ cauchyArcSupport L := ⟨hs,ht,hne⟩
    simp only [F, R, cauchyArcRemainderKernel, indicator_of_mem hz,
      cauchyArcPhysicalNormalKernel, cauchyArcPhysicalError, cauchyArcNormalZ,
      mul_one, Complex.ofReal_sub, one_div]
    ring
  refine ⟨(integrable_congr he).1 (hf.add hr), ?_⟩
  rw [d8WholeArc_remainder_integral_on (τ*h) s f]
  change (∫ t in S, F t) + _ = _
  rw [← integral_const_mul]
  change (∫ t in S, F t) + (∫ t in S, R t) = _
  rw [← integral_add hf hr]
  exact integral_congr_ae he

/-- The bounded whole operator is the normalized physical Cauchy
integral at each positive displacement, as an exact AE equality. -/
theorem d8WholeArcNormalOp_physical
    (D : CauchyWholeArcTangentData γ v Λ L) {h : ℝ} (hh : 0 < h)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (f : CauchyArcL2) :
    (d8WholeArcNormalOp D σ τ h f : ℝ → ℂ) =ᵐ[volume]
      (Icc 0 L).indicator (fun s => ∫ t in Icc 0 L,
        cauchyArcPhysicalNormalKernel γ v σ (τ*h) s t * f t) := by
  rw [d8WholeArcNormalOp_decomp]
  let F := cauchyArcNormalOp (d8FlatArcData D.length_nonneg) σ τ h f
  let R := d8WholeArcRemainderOp D (τ*h) f
  change ((F + cauchyArcCauchyScale σ • R : CauchyArcL2) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add F (cauchyArcCauchyScale σ • R),
    Lp.coeFn_smul (cauchyArcCauchyScale σ) R,
    cauchyArcNormalOp_physical (d8FlatArcData D.length_nonneg) hh σ τ hτ f,
    d8WholeArcRemainderOp_ae D (τ*h) f] with s hsum hsm hFa hRa
  rw [hsum, Pi.add_apply, hsm, Pi.smul_apply, hFa, hRa]
  by_cases hs : s ∈ Icc 0 L
  · rw [indicator_of_mem hs, indicator_of_mem hs, smul_eq_mul]
    exact (d8WholeArc_physical_row D hh σ τ hτ hs f).2
  · have hz (t : ℝ) : (s,t) ∉ cauchyArcSupport L := fun hst => hs hst.1
    have hR : (∫ t, cauchyArcRemainderKernel γ v L (τ*h) (s,t) * f t) = 0 := by
      simp only [cauchyArcRemainderKernel, indicator_of_notMem (hz _), zero_mul, integral_zero]
    rw [indicator_of_notMem hs, indicator_of_notMem hs, hR, smul_zero, add_zero]

end
end Nuttall.DeficitI
