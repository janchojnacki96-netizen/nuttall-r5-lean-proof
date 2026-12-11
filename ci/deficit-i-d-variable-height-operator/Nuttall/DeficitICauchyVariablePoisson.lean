import Nuttall.DeficitICauchyPoissonPointwiseFactor
import Nuttall.DeficitICauchyWholeGraphComparison
import Nuttall.DeficitICauchyParameterTransport

/-! The signed flat row at a measurable variable height and shift. A
pointwise fixed-height factorization permits variable evaluation. Positive
Poisson domination is used only after the boundary cancellation. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Convolution

namespace Nuttall.DeficitI

def cauchyVariablePoissonKernel (S : Set ℝ) (h x : ℝ → ℝ) : ℝ × ℝ → ℂ :=
  (Prod.fst ⁻¹' S).indicator (fun z =>
    ((2*cauchyNormalPoisson (h z.1) (z.1+x z.1-z.2) : ℝ) : ℂ))

theorem cauchyVariablePoissonKernel_measurable {S : Set ℝ} {h x : ℝ → ℝ}
    (hS : MeasurableSet S) (hh : Measurable h) (hx : Measurable x) :
    Measurable (cauchyVariablePoissonKernel S h x) := by
  have hH : Measurable (fun z : ℝ × ℝ => h z.1) := hh.comp measurable_fst
  have hX : Measurable (fun z : ℝ × ℝ => z.1+x z.1-z.2) :=
    (measurable_fst.add (hx.comp measurable_fst)).sub measurable_snd
  have hP : Measurable (fun z : ℝ × ℝ => cauchyNormalPoisson (h z.1) (z.1+x z.1-z.2)) := by
    unfold cauchyNormalPoisson
    exact hH.div (measurable_const.mul ((hX.pow_const _).add (hH.pow_const _)))
  exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hP)).indicator
    (measurable_fst hS)

private theorem cauchyVariablePoisson_mass_domination {ρ D : ℝ} (hρ : 0 < ρ)
    {g a : ℝ → ℝ}
    (hg : MeasurePreserving g volume volume) (hG : MeasurableEmbedding g)
    (ha : Measurable a) (ha₀ : ∀ t, 0 ≤ a t)
    (haB : ∀ t, a t ≤ (2*D)*cauchyNormalPoisson ρ (g t)) :
    Integrable a volume ∧ (∫ t, a t) ≤ D := by
  have hm := cauchyNormalPoisson_mass hρ
  have hB : Integrable (fun t => (2*D)*cauchyNormalPoisson ρ (g t)) volume :=
    hg.integrable_comp_of_integrable (hm.1.const_mul (2*D))
  have haI : Integrable a volume := hB.mono' ha.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ha₀ t)]
    exact haB t)
  refine ⟨haI, (integral_mono_ae haI hB (ae_of_all _ haB)).trans_eq ?_⟩
  calc
    (∫ t, (2*D)*cauchyNormalPoisson ρ (g t)) = ∫ t, (2*D)*cauchyNormalPoisson ρ t :=
      hg.integral_comp hG (fun t => (2*D)*cauchyNormalPoisson ρ t)
    _ = D := by rw [integral_const_mul,hm.2]; ring

/-- Schur with constant weights, dominated by one real Poisson kernel,
on full-line L² with exact zero extension on the target. -/
theorem cauchyVariablePoisson_operator {S : Set ℝ} {h x : ℝ → ℝ} {ρ c C B : ℝ}
    (hS : MeasurableSet S) (hh : Measurable h) (hx : Measurable x)
    (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlo : ∀ s ∈ S, c*ρ ≤ h s) (hhi : ∀ s ∈ S, h s ≤ C*ρ)
    (hcone : ∀ s ∈ S, |x s| ≤ B*h s) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ C*(2+(2*(B*C)^2+1)/(c^2)) ∧
      ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[volume] fun s =>
        ∫ t, cauchyVariablePoissonKernel S h x (s,t)*f t := by
  let D := C*(2+(2*(B*C)^2+1)/(c^2))
  let K := cauchyVariablePoissonKernel S h x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : Measurable K := cauchyVariablePoissonKernel_measurable hS hh hx
  have hmaj (s t : ℝ) : ‖K (s,t)‖ ≤ (2*D)*cauchyNormalPoisson ρ (s-t) := by
    by_cases hs : s ∈ S
    · have hs' : (s,t) ∈ Prod.fst ⁻¹' S := hs
      have hh₀ : 0 < h s := (mul_pos hc hρ).trans_le (hlo s hs)
      change ‖cauchyVariablePoissonKernel S h x (s,t)‖ ≤ _
      rw [cauchyVariablePoissonKernel,indicator_of_mem hs',Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (cauchyNormalPoisson_nonneg hh₀ _))]
      have hshift : s+x s-t = (s-t)-(-x s) := by ring
      rw [hshift]
      have hcone' : |(-x s)| ≤ B*h s := by rw [abs_neg]; exact hcone s hs
      have H := cauchyHeightGraph_variablePoisson_le_fixed hρ hc hC hB
        (hlo s hs) (hhi s hs) hcone' (u := s-t)
      simpa only [D,mul_assoc] using mul_le_mul_of_nonneg_left H (by norm_num : (0 : ℝ) ≤ 2)
    · have hs' : (s,t) ∉ Prod.fst ⁻¹' S := hs
      change ‖cauchyVariablePoissonKernel S h x (s,t)‖ ≤ _
      rw [cauchyVariablePoissonKernel,indicator_of_notMem hs',norm_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hD) (cauchyNormalPoisson_nonneg hρ _)
  have data : CauchyWeightedSchurData volume K (fun _ => 1) D := by
    refine ⟨hK,measurable_const,fun _ => zero_le_one,ae_of_all _ fun _ => zero_lt_one,hD,?_,?_⟩
    · refine ae_of_all _ fun s => ?_
      have hRow : Measurable (fun t : ℝ => ‖K (s,t)‖) :=
        (hK.comp (measurable_const.prodMk measurable_id)).norm
      simp only [mul_one]
      exact cauchyVariablePoisson_mass_domination hρ (D := D)
        (g := fun t : ℝ => s-t) (a := fun t : ℝ => ‖K (s,t)‖)
        (Measure.measurePreserving_sub_left volume s) (measurableEmbedding_subLeft s)
        hRow (fun _ => norm_nonneg _) (hmaj s)
    · refine ae_of_all _ fun t => ?_
      have hm : MeasurePreserving (fun s : ℝ => s-t) volume volume := by
        simpa only [sub_eq_add_neg] using
          measurePreserving_add_right (volume : Measure ℝ) (-t)
      have he : MeasurableEmbedding (fun s : ℝ => s-t) := by
        simpa only [sub_eq_add_neg] using measurableEmbedding_addRight (-t)
      have hCol : Measurable (fun s : ℝ => ‖K (s,t)‖) :=
        (hK.comp (measurable_id.prodMk measurable_const)).norm
      simp only [mul_one]
      exact cauchyVariablePoisson_mass_domination hρ (D := D)
        (g := fun s : ℝ => s-t) (a := fun s : ℝ => ‖K (s,t)‖)
        hm he hCol (fun _ => norm_nonneg _) (fun s => hmaj s t)
  obtain ⟨T,hT,hR⟩ := cauchyWeightedSchur_operator data
  exact ⟨T,hT,fun f => (hR f).2⟩

def cauchyVariableNormalRow (h x : ℝ → ℝ) (σ : ℂ) (τ : ℝ)
    (f : CauchyArcL2) (s : ℝ) : ℂ :=
  ∫ t, (cauchyArcCauchyScale σ *
    (-(↑(s+x s-t) : ℂ)-(↑(τ*h s) : ℂ)*Complex.I)⁻¹)*f t

/-- Uniform estimate for the actual signed flat Cauchy rows with measurable
height and shift. The target is in the restricted height measure, not
the whole padded parameter line. -/
theorem cauchyVariableNormal_operatorOn {S : Set ℝ} {h x : ℝ → ℝ} {ρ c C B : ℝ}
    (hS : MeasurableSet S) (hh : Measurable h) (hx : Measurable x)
    (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlo : ∀ s ∈ S, c*ρ ≤ h s) (hhi : ∀ s ∈ S, h s ≤ C*ρ)
    (hcone : ∀ s ∈ S, |x s| ≤ B*h s)
    (σ : ℂ) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    ∃ T : CauchyArcL2 →L[ℂ] Lp ℂ 2 ((volume : Measure ℝ).restrict S),
      ‖T‖ ≤ (C*(2+(2*(B*C)^2+1)/(c^2)))*‖σ‖ ∧
      ∀ f : CauchyArcL2, (T f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ).restrict S]
        cauchyVariableNormalRow h x σ τ f := by
  let D := C*(2+(2*(B*C)^2+1)/(c^2))
  obtain ⟨P,hP,hPR⟩ := cauchyVariablePoisson_operator hS hh hx hρ hc hC hB hlo hhi hcone
  let G : CauchyArcOp := cauchyNormalOperator 0 (σ*(τ : ℂ)) σ
  let R := cauchyLpRestrict (volume : Measure ℝ) S
  have hG : ‖G‖ ≤ ‖σ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ)
    (cauchyNormal_full_operator_norm_le 0 σ τ hτ)
  let T := R.comp (P.comp G)
  have hPG : ‖P.comp G‖ ≤ D*‖σ‖ := (ContinuousLinearMap.opNorm_comp_le P G).trans
    (mul_le_mul hP hG (norm_nonneg _) (by dsimp [D]; positivity))
  have hT : ‖T‖ ≤ D*‖σ‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le R (P.comp G)).trans ?_
    calc
      ‖R‖*‖P.comp G‖ ≤ 1*‖P.comp G‖ :=
        mul_le_mul_of_nonneg_right (cauchyLpRestrict_norm_le volume S) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hPG
  refine ⟨T,hT,?_⟩
  intro f
  have hae := (hPR (G f)).filter_mono
    (ae_mono (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := S)))
  filter_upwards [cauchyLpRestrict_ae S (P (G f)),hae,ae_restrict_mem hS] with s hsT hsP hs
  change T f s = P (G f) s at hsT
  rw [hsT,hsP]
  have hh₀ : 0 < h s := (mul_pos hc hρ).trans_le (hlo s hs)
  have hFactor : cauchyVariableNormalRow h x σ τ f s =
      (2 : ℂ)*(∫ t, (cauchyNormalPoisson (h s) (s+x s-t) : ℂ)*G f t) := by
    simpa only [cauchyVariableNormalRow,cauchyArcCauchyScale,
      convolution_lsmul_swap,smul_eq_mul,G] using
      cauchyNormal_full_eq_twicePoisson_pointwise hh₀ σ τ hτ f (s+x s)
  have hp (t : ℝ) : cauchyVariablePoissonKernel S h x (s,t) =
      (2 : ℂ)*(cauchyNormalPoisson (h s) (s+x s-t) : ℂ) := by
    have hs' : (s,t) ∈ Prod.fst ⁻¹' S := hs
    rw [cauchyVariablePoissonKernel,indicator_of_mem hs']
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [hFactor]
  simp only [hp,mul_assoc,integral_const_mul]

end Nuttall.DeficitI
