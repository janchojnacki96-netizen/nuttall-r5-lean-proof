import Nuttall.DeficitICauchyVariablePoisson
import Nuttall.DeficitICauchyHeightGraphRemainder
import Nuttall.DeficitICauchyHeightGraphTangentShift

/-! A signed two-graph Cauchy block at a common height window.
The flat part is the whole-line signed operator applied to exact zero
extension, never an estimate of the absolute singular kernel. -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ENNReal

namespace Nuttall.DeficitI

def cauchyHeightPairKernel (g g₁ d : ℝ → ℝ) (ε : ℝ) (σ : ℂ) (s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ *
    (((g₁ t : ℂ)+Complex.I) /
      (((g t-g s-ε*d s : ℝ) : ℂ)+((t-s : ℝ) : ℂ)*Complex.I))

private def cauchyHeightPairFlat (h x : ℝ → ℝ) (σ : ℂ) (τ s t : ℝ) : ℂ :=
  cauchyArcCauchyScale σ *
    (-(↑(s+x s-t) : ℂ)-(↑(τ*h s) : ℂ)*Complex.I)⁻¹

private theorem d8HeightPairFlat_norm
    {h x : ℝ → ℝ} {σ : ℂ} {τ s : ℝ} (hh : 0 < h s) (hτ : τ = 1 ∨ τ = -1) (t : ℝ) :
    ‖cauchyHeightPairFlat h x σ τ s t‖ ≤ ‖cauchyArcCauchyScale σ‖/(h s) := by
  let z : ℂ := -(↑(s+x s-t) : ℂ)-(↑(τ*h s) : ℂ)*Complex.I
  have hz : z.im = -(τ*h s) := by simp [z,Complex.mul_im]
  have hτA : |τ| = 1 := by rcases hτ with ht | ht <;> simp [ht]
  have hb : h s ≤ ‖z‖ := calc
    _ = |z.im| := by rw [hz,abs_neg,abs_mul,hτA,one_mul,abs_of_pos hh]
    _ ≤ _ := Complex.abs_im_le_norm z
  change ‖cauchyArcCauchyScale σ * z⁻¹‖ ≤ _
  rw [norm_mul,norm_inv,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hh hb

private theorem d8HeightPair_integrable_mul
    {μ : Measure ℝ} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ)
    {K : ℝ → ℂ} {A : ℝ} (hK : Measurable K) (hA : ∀ᵐ t ∂μ, ‖K t‖ ≤ A) :
    Integrable (fun t => K t*f t) μ := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine (hf.norm.const_mul A).mono' (hK.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hA] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- The actual normalized signed Cauchy block between the two distinct
graphs on a common compact height interval. The orientation factor σ
is independent of which graph is the target (the sign ε).
Here the Hilbert spaces are Lebesgue height spaces; physical arclength
density is transported separately. -/
theorem cauchyHeightPair_operator
    {a b ρ c C B K V ε : ℝ} {g g₁ d : ℝ → ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hg : Measurable g) (hg₁ : Measurable g₁) (hd : Measurable d)
    (hε : ε = 1 ∨ ε = -1) (σ : ℂ)
    (hSlope : ∀ s ∈ Icc a b, |g₁ s| ≤ B)
    (hLo : ∀ s ∈ Icc a b, c*ρ ≤ d s) (hHi : ∀ s ∈ Icc a b, d s ≤ C*ρ)
    (hv : ∀ s ∈ Icc a b, ‖(g₁ s : ℂ)+Complex.I‖ ≤ V)
    (hlin : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g₁ t-g₁ s| ≤ K*|t-s|)
    (hquad : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |g t-g s-(t-s)*g₁ s| ≤ K*(t-s)^2/2) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let c₀ := c/(1+B^2)
    let A := C*(2+(2*(B*C)^2+1)/(c₀^2))
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ‖T‖ ≤ A*‖σ‖ + ‖cauchyArcCauchyScale σ‖*(K+V*K/2)*(b-a) ∧
      ∀ f : Lp ℂ 2 μ, (T f : ℝ → ℂ) =ᵐ[μ]
        fun s => ∫ t, cauchyHeightPairKernel g g₁ d ε σ s t * f t ∂μ := by
  intro μ c₀ A
  let S := Icc a b
  have hS : MeasurableSet S := measurableSet_Icc
  have hμ : μ Set.univ = ENNReal.ofReal (b-a) := by
    change ((volume : Measure ℝ).restrict S) Set.univ = _
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  let h (s : ℝ) := d s/(1+(g₁ s)^2)
  let x (s : ℝ) := ε*g₁ s*h s
  let τ := -ε
  let δ (s : ℝ) := ε*d s
  have hh : Measurable h := by dsimp only [h]; fun_prop
  have hx : Measurable x := by dsimp only [x]; fun_prop
  have hδ : Measurable δ := by dsimp only [δ]; fun_prop
  have hc₀ : 0 < c₀ := div_pos hc (by positivity)
  have hτ : τ = 1 ∨ τ = -1 := by rcases hε with ht | ht <;> simp [τ,ht]
  have hsGeom (s : ℝ) (hs : s ∈ S) :=
    d8HeightGraph_tangentShift hρ hc hε (hSlope s hs) (hLo s hs) (hHi s hs)
  obtain ⟨P,hP,hPR⟩ := cauchyVariableNormal_operatorOn hS hh hx hρ hc₀ hC hB
    (fun s hs => (hsGeom s hs).2.1) (fun s hs => (hsGeom s hs).2.2.1)
    (fun s hs => (hsGeom s hs).2.2.2.1) σ τ hτ
  obtain ⟨R,hR,hRR⟩ := cauchyHeightGraph_remainder_operator hab hab hK hV hg hg₁ hδ σ hv hlin hquad
  have hSq : Real.sqrt ((b-a)*(b-a)) = b-a := by
    rw [← pow_two,Real.sqrt_sq (sub_nonneg.mpr hab)]
  rw [hSq] at hR
  let E := (cauchyLpZeroExtend (volume : Measure ℝ) hS).toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖cauchyLpZeroExtend (volume : Measure ℝ) hS f‖ ≤ 1*‖f‖
    rw [LinearIsometry.norm_map,one_mul]
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := P.comp E+R
  have hPE : ‖P.comp E‖ ≤ A*‖σ‖ := (ContinuousLinearMap.opNorm_comp_le P E).trans <| calc
    _ ≤ ‖P‖*1 := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hP
  refine ⟨T,(norm_add_le _ _).trans (add_le_add hPE hR),?_⟩
  intro f
  filter_upwards [Lp.coeFn_add ((P.comp E) f) (R f),hPR (E f),hRR f,ae_restrict_mem hS]
    with s hAdd hFP hFR hs
  let Flat := cauchyHeightPairFlat h x σ τ s
  let Rem (t : ℝ) := cauchyHeightGraph_remainderKernel g g₁ δ σ (s,t)
  have hFlatRow : cauchyVariableNormalRow h x σ τ (E f) s =
      ∫ t, Flat t*f t ∂μ := by
    calc
      _ = ∫ t, Flat t*S.indicator (f : ℝ → ℂ) t := by
        unfold cauchyVariableNormalRow
        apply integral_congr_ae
        exact (cauchyLpZeroExtend_ae hS f).mono fun t ht => by
          change Flat t*(E f) t = Flat t*S.indicator (f : ℝ → ℂ) t
          exact congrArg (fun z : ℂ => Flat t*z) ht
      _ = ∫ t, S.indicator (fun t => Flat t*f t) t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          by_cases ht : t ∈ S <;> simp [ht]
      _ = _ := integral_indicator hS
  have hFlatMeas : Measurable Flat := by
    change Measurable (fun t : ℝ => cauchyArcCauchyScale σ *
      (-(↑(s+x s-t) : ℂ)-(↑(τ*h s) : ℂ)*Complex.I)⁻¹)
    fun_prop
  have hRemMeas : Measurable Rem :=
    (cauchyHeightGraph_remainderKernel_measurable hg hg₁ hδ σ).comp
      (measurable_const.prodMk measurable_id)
  have hIF := d8HeightPair_integrable_mul f hFlatMeas <|
    Filter.Eventually.of_forall (d8HeightPairFlat_norm (x := x) (σ := σ) (hsGeom s hs).1 hτ)
  have hIR := d8HeightPair_integrable_mul f hRemMeas <|
    (ae_restrict_mem hS).mono fun t ht => by
      change ‖cauchyArcCauchyScale σ * _‖ ≤ ‖cauchyArcCauchyScale σ‖*(K+V*K/2)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (cauchyHeightGraph_signedKernel_remainder_le hK hV (hv s hs)
          (hlin s hs t ht) (hquad s hs t ht) (d := δ s)) (norm_nonneg _)
  change T f s = _
  change T f s = (P (E f)) s+(R f) s at hAdd
  rw [hAdd,hFP,hFlatRow,hFR,← integral_add hIF hIR]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    have hp : -(↑(s+x s-t) : ℂ) = ((t-s-x s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]
      push_cast
      ring
    have ht := (hsGeom s hs).2.2.2.2.2 (t-s)
    change ((g₁ s : ℂ)+Complex.I) /
      ((((t-s)*g₁ s-ε*d s : ℝ) : ℂ)+((t-s : ℝ) : ℂ)*Complex.I) =
        ((((t-s)-x s : ℝ) : ℂ)-((τ*h s : ℝ) : ℂ)*Complex.I)⁻¹ at ht
    change Flat t*f t+Rem t*f t = _
    dsimp only [Flat,cauchyHeightPairFlat]
    rw [hp,← ht]
    simp only [Rem,cauchyHeightGraph_remainderKernel,δ,cauchyHeightPairKernel]
    ring

end Nuttall.DeficitI
