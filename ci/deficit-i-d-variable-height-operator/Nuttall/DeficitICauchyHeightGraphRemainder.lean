import Nuttall.DeficitICauchyWholeGraphComparison
import Nuttall.DeficitICauchySeparatedBlocks

/-! The regular signed difference of the actual height-graph row and
the tangent row gives a square-integrable finite rectangle kernel.
This estimate never applies to the singular tangent row itself. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

def cauchyHeightGraph_remainderKernel (g g₁ δ : ℝ → ℝ) (σ : ℂ) (z : ℝ × ℝ) : ℂ :=
  let s := z.1
  let t := z.2
  let u := t-s
  let p : ℂ := ((g t-g s-δ s : ℝ) : ℂ)+(u : ℂ)*Complex.I
  let q : ℂ := ((u*g₁ s-δ s : ℝ) : ℂ)+(u : ℂ)*Complex.I
  cauchyArcCauchyScale σ *
    ((((g₁ t : ℝ) : ℂ)+Complex.I)/p-(((g₁ s : ℝ) : ℂ)+Complex.I)/q)

theorem cauchyHeightGraph_remainderKernel_measurable {g g₁ δ : ℝ → ℝ}
    (hg : Measurable g) (hg₁ : Measurable g₁) (hδ : Measurable δ) (σ : ℂ) :
    Measurable (cauchyHeightGraph_remainderKernel g g₁ δ σ) := by
  unfold cauchyHeightGraph_remainderKernel
  fun_prop

/-- Exact regular remainder operator, between the two compact physical
height intervals in Lebesgue measure. The Taylor assumptions are those
of the source graph across both height intervals. -/
theorem cauchyHeightGraph_remainder_operator
    {a b c e K V : ℝ} {g g₁ δ : ℝ → ℝ}
    (hab : a ≤ b) (hce : c ≤ e) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hg : Measurable g) (hg₁ : Measurable g₁) (hδ : Measurable δ) (σ : ℂ)
    (hv : ∀ s ∈ Icc a b, ‖((g₁ s : ℝ) : ℂ)+Complex.I‖ ≤ V)
    (hlin : ∀ s ∈ Icc a b, ∀ t ∈ Icc c e, |g₁ t-g₁ s| ≤ K * |t-s|)
    (hquad : ∀ s ∈ Icc a b, ∀ t ∈ Icc c e,
      |g t-g s-(t-s)*g₁ s| ≤ K*(t-s)^2/2) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := (volume : Measure ℝ).restrict (Icc c e)
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ,
      ‖T‖ ≤ (‖cauchyArcCauchyScale σ‖*(K+V*K/2))*Real.sqrt ((b-a)*(e-c)) ∧
      ∀ f : Lp ℂ 2 ν, (T f : ℝ → ℂ) =ᵐ[μ]
        fun s => ∫ t, cauchyHeightGraph_remainderKernel g g₁ δ σ (s,t)*f t ∂ν := by
  intro μ ν
  let Q := cauchyHeightGraph_remainderKernel g g₁ δ σ
  let N := ‖cauchyArcCauchyScale σ‖*(K+V*K/2)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hQ : Measurable Q := cauchyHeightGraph_remainderKernel_measurable hg hg₁ hδ σ
  have hμ : μ Set.univ = ENNReal.ofReal (b-a) := by
    change (volume : Measure ℝ).restrict (Icc a b) Set.univ = _
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
  have hν : ν Set.univ = ENNReal.ofReal (e-c) := by
    change (volume : Measure ℝ).restrict (Icc c e) Set.univ = _
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hμmem : ∀ᵐ s ∂μ, s ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hνmem : ∀ᵐ t ∂ν, t ∈ Icc c e := ae_restrict_mem measurableSet_Icc
  have hmem : ∀ᵐ z ∂(μ.prod ν), z ∈ Icc a b ×ˢ Icc c e :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2 <|
      hμmem.mono fun s hs => hνmem.mono fun t ht => ⟨hs,ht⟩
  have hbound : ∀ᵐ z ∂(μ.prod ν), ‖Q z‖^2 ≤ N^2 := hmem.mono fun z hz => by
    have H := cauchyHeightGraph_signedKernel_remainder_le hK hV (hv z.1 hz.1)
      (hlin z.1 hz.1 z.2 hz.2) (hquad z.1 hz.1 z.2 hz.2) (d := δ z.1)
    have hn : ‖Q z‖ ≤ N := by
      dsimp only [Q,cauchyHeightGraph_remainderKernel,N]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left H (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hconst : Integrable (fun _ : ℝ × ℝ => N^2) (μ.prod ν) := integrable_const _
  have hInt : Integrable (fun z => ‖Q z‖^2) (μ.prod ν) := by
    refine hconst.mono' (hQ.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hbound] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hz
  have hvol : (μ.prod ν).real Set.univ = (b-a)*(e-c) := by
    change ((μ.prod ν) Set.univ).toReal = _
    rw [← univ_prod_univ,Measure.prod_prod,hμ,hν,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),ENNReal.toReal_ofReal (sub_nonneg.mpr hce)]
  have hcap : (∫ z, ‖Q z‖^2 ∂(μ.prod ν)) ≤ N^2*((b-a)*(e-c)) := calc
    _ ≤ ∫ _z : ℝ × ℝ, N^2 ∂(μ.prod ν) := integral_mono_ae hInt hconst hbound
    _ = _ := by rw [integral_const,hvol,smul_eq_mul]; ring
  have hC : 0 ≤ N^2*((b-a)*(e-c)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hce))
  obtain ⟨T,hT,hTR⟩ := cauchySquareKernel_operator hQ hInt hC hcap
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN] at hT
  exact ⟨T,hT,fun f => (hTR f).2⟩

end Nuttall.DeficitI
