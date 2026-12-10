import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace Nuttall.DeficitI.ScalarOuter

open MeasureTheory Set
open scoped Interval

noncomputable section

def arcMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

def endpointEnvelope (t : ℝ) : ℝ :=
  t ^ (-1/2 : ℝ) + (1-t) ^ (-1/2 : ℝ)

private theorem halfPower_integrable :
    IntervalIntegrable
      (fun t : ℝ => t ^ (-1/2 : ℝ))
      volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow'
    (by norm_num)

private theorem halfPower_reflected :
    IntervalIntegrable
      (fun t : ℝ => (1-t) ^ (-1/2 : ℝ))
      volume 0 1 := by
  simpa using
    (halfPower_integrable.comp_sub_left (1 : ℝ)).symm

theorem endpointEnvelope_integrable :
    Integrable endpointEnvelope arcMeasure := by
  change IntegrableOn endpointEnvelope (Ioo (0:ℝ) 1)
  exact
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (by norm_num : (0:ℝ) ≤ 1)).mp
      (halfPower_integrable.add halfPower_reflected)

private theorem halfPower_integral :
    (∫ t : ℝ in (0:ℝ)..1,
      t ^ (-1/2 : ℝ)) = 2 := by
  rw [integral_rpow
    (Or.inl (by norm_num : -1 < (-1/2 : ℝ)))]
  norm_num [Real.zero_rpow]

theorem endpointEnvelope_integral :
    (∫ t, endpointEnvelope t ∂arcMeasure) = 4 := by
  have H :
      (∫ t : ℝ in (0:ℝ)..1,
        (1-t) ^ (-1/2 : ℝ)) = 2 := by
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ => t ^ (-1/2 : ℝ)) 1]
    simpa using halfPower_integral
  change (∫ t in Ioo (0:ℝ) 1,
    endpointEnvelope t) = 4
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le
      (by norm_num : (0:ℝ) ≤ 1)]
  unfold endpointEnvelope
  rw [intervalIntegral.integral_add
    halfPower_integrable halfPower_reflected,
    halfPower_integral, H]
  norm_num

private theorem ae_arc :
    ∀ᵐ t ∂arcMeasure, t ∈ Ioo (0:ℝ) 1 := by
  exact ae_restrict_mem measurableSet_Ioo

/-- Endpoint convergence is a conclusion,
not an integrability hypothesis. -/
theorem arcKernel_mass
    {k : ℝ → ℂ} {M : ℝ}
    (hk : Measurable k)
    (hmajor : ∀ t ∈ Ioo (0:ℝ) 1,
      ‖k t‖ ≤ M * endpointEnvelope t) :
    Integrable k arcMeasure ∧
      (∫ t, ‖k t‖ ∂arcMeasure) ≤ 4*M := by
  have hE :=
    endpointEnvelope_integrable.const_mul M
  have hb : ∀ᵐ t ∂arcMeasure,
      ‖k t‖ ≤ M * endpointEnvelope t := by
    filter_upwards [ae_arc] with t ht
    exact hmajor t ht
  have hi : Integrable k arcMeasure :=
    hE.mono' hk.aestronglyMeasurable hb
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ t, M * endpointEnvelope t ∂arcMeasure :=
      integral_mono_ae hi.norm hE hb
    _ = 4*M := by
      rw [integral_const_mul, endpointEnvelope_integral]
      ring

/-- Subtracting the value at a nearest point
removes the distance-to-contour singularity. -/
theorem nearest_quotient_bound
    {s s0 w h h0 : ℂ} {L : ℝ}
    (hL : 0 ≤ L)
    (hw : 0 < ‖s-w‖)
    (hnear : ‖s0-w‖ ≤ ‖s-w‖)
    (hlip : ‖h-h0‖ ≤ L*‖s-s0‖) :
    ‖(h-h0)/(s-w)‖ ≤ 2*L := by
  have hd : ‖s-s0‖ ≤ 2*‖s-w‖ := calc
    ‖s-s0‖ = ‖(s-w)+(w-s0)‖ := by
      rw [show (s-w)+(w-s0)=s-s0 by ring]
    _ ≤ ‖s-w‖ + ‖w-s0‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_sub_rev w s0]
      linarith
  rw [norm_div, div_le_iff₀ hw]
  calc
    _ ≤ L*‖s-s0‖ := hlip
    _ ≤ L*(2*‖s-w‖) :=
      mul_le_mul_of_nonneg_left hd hL
    _ = _ := by ring

/-- Exact regularization on one parameterized arc.
No Plemelj formula or endpoint convergence
is assumed. -/
theorem regularized_arc
    {γ k h : ℝ → ℂ}
    {w s0 h0 : ℂ} {M L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (hγ : Measurable γ)
    (hk : Measurable k)
    (hh : Measurable h)
    (hmajor : ∀ t ∈ Ioo (0:ℝ) 1,
      ‖k t‖ ≤ M * endpointEnvelope t)
    (hsep : ∀ t ∈ Ioo (0:ℝ) 1,
      δ ≤ ‖γ t-w‖)
    (hnear : ∀ t ∈ Ioo (0:ℝ) 1,
      ‖s0-w‖ ≤ ‖γ t-w‖)
    (hlip : ∀ t ∈ Ioo (0:ℝ) 1,
      ‖h t-h0‖ ≤ L*‖γ t-s0‖) :
    let B := fun t => k t / (γ t-w)
    let R := fun t => (h t-h0) * B t
    Integrable B arcMeasure ∧
    Integrable R arcMeasure ∧
    Integrable (fun t => h t * B t) arcMeasure ∧
    (∫ t, h t * B t ∂arcMeasure) =
      h0 * (∫ t, B t ∂arcMeasure) +
        (∫ t, R t ∂arcMeasure) ∧
    ‖∫ t, R t ∂arcMeasure‖ ≤ 8*L*M := by
  intro B R

  obtain ⟨hki, hkm⟩ := arcKernel_mass hk hmajor

  have hBm : Measurable B :=
    hk.div (hγ.sub measurable_const)

  have hBi : Integrable B arcMeasure := by
    refine (hki.norm.div_const δ).mono'
      hBm.aestronglyMeasurable ?_
    filter_upwards [ae_arc] with t ht
    change ‖k t/(γ t-w)‖ ≤ ‖k t‖/δ
    rw [norm_div]
    exact div_le_div_of_nonneg_left
      (norm_nonneg _) hδ (hsep t ht)

  have hRm : Measurable R :=
    (hh.sub measurable_const).mul hBm

  have hRb : ∀ᵐ t ∂arcMeasure,
      ‖R t‖ ≤ (2*L)*‖k t‖ := by
    filter_upwards [ae_arc] with t ht
    have H := nearest_quotient_bound hL
      (hδ.trans_le (hsep t ht))
      (hnear t ht) (hlip t ht)
    change ‖(h t-h0)*(k t/(γ t-w))‖ ≤ _
    rw [norm_mul, norm_div]
    rw [norm_div] at H
    calc
      _ = (‖h t-h0‖/‖γ t-w‖)*‖k t‖ := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        H (norm_nonneg _)

  have hRmajor := hki.norm.const_mul (2*L)

  have hRi : Integrable R arcMeasure :=
    hRmajor.mono' hRm.aestronglyMeasurable hRb

  have hsplit :
      (fun t => h t * B t) =
        (fun t => h0 * B t + R t) := by
    funext t
    change h t * B t =
      h0 * B t + (h t-h0)*B t
    ring

  have hAi :
      Integrable (fun t => h t*B t) arcMeasure := by
    rw [hsplit]
    exact (hBi.const_mul h0).add hRi

  refine ⟨hBi, hRi, hAi, ?_, ?_⟩
  · rw [hsplit, integral_add
      (hBi.const_mul h0) hRi, integral_const_mul]
  · calc
      _ ≤ ∫ t, ‖R t‖ ∂arcMeasure :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, (2*L)*‖k t‖ ∂arcMeasure :=
        integral_mono_ae hRi.norm hRmajor hRb
      _ = (2*L)*(∫ t, ‖k t‖ ∂arcMeasure) :=
        integral_const_mul _ _
      _ ≤ (2*L)*(4*M) :=
        mul_le_mul_of_nonneg_left hkm
          (by positivity)
      _ = _ := by ring

#print axioms endpointEnvelope_integrable
#print axioms endpointEnvelope_integral
#print axioms arcKernel_mass
#print axioms nearest_quotient_bound
#print axioms regularized_arc

end

end Nuttall.DeficitI.ScalarOuter
