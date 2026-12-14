import Nuttall.DeficitIActualStoppedHNonrealEventOppositeCaps

namespace Nuttall.DeficitII

open Nuttall.DeficitI TruncatedDeformation
open Complex Set Metric Filter MeasureTheory
open scoped Topology Interval

noncomputable section

set_option maxHeartbeats 1800000 in
/-- Opposite horizontal sides of a true event in the finite-face
telescope have a common ordinary limit. Inputs are the actual finite
physical contact fibres, ordinary literal-row continuity off those
fibres and the true fixed-q section majorant. Also retains the actual interval integrability of every nearby cap. No contact representative
has to be patched or assumed continuous. -/
theorem firstMode_horizontal_flux_limit_of_majorant
    (H : ℂ → ℂ) (Bad : Set ℂ) {l r y e : ℝ} (hlr : l ≤ r) (he : 0 < e) {pole : ℂ}
    (hY : y≠pole.im) (m : ℝ → ℝ)
    (hFin : ∀ t : ℝ, |t-y| < e → {x : ℝ | cartPoint x t∈Bad}.Finite) :
    let flux := fun t : ℝ => ∫ x in l..r,
      H (cartPoint x t)/(cartPoint x t-pole)
    (∀ t : ℝ, |t-y| < e → ∀ z∉Bad, z.im=t → ContinuousAt H z) →
    IntervalIntegrable m volume l r →
    (∀ t : ℝ, |t-y| < e → ∀ᵐ x : ℝ ∂volume, x∈Icc l r →
      ‖H (cartPoint x t)‖ ≤ m x) →
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) ∧
    (∀ᶠ t in 𝓝 y, IntervalIntegrable (fun x : ℝ =>
      H (cartPoint x t)/(cartPoint x t-pole)) volume l r) := by
  intro flux hLoc hInt hCap
  let Δ := |y-pole.im|/2
  have hΔ : 0 < Δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hY)) (by norm_num)
  have hδ : 0 < min e Δ := lt_min he hΔ
  have hN : ∀ᶠ t : ℝ in 𝓝 y, |t-y| < min e Δ := by
    filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
    simpa only [mem_ball,Real.dist_eq] using ht
  have hDen (x t : ℝ) (ht : |t-y| < Δ) : Δ ≤ ‖cartPoint x t-pole‖ := by
    have hAbs := Complex.abs_im_le_norm (cartPoint x t-pole)
    rw [Complex.sub_im,cartPoint_im] at hAbs
    have htA : |y-pole.im| ≤ |y-t|+|t-pole.im| := by
      calc
        _ = |(y-t)+(t-pole.im)| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm y t] at htA
    dsimp only [Δ] at ht ⊢
    linarith only [ht,hAbs,htA]
  let K := fun t x : ℝ => H (cartPoint x t)/(cartPoint x t-pole)
  have hm : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (K t) (volume.restrict (Ι l r)) := by
    filter_upwards [hN] with t ht
    have hte : |t-y| < e := ht.trans_le (min_le_left _ _)
    have htΔ : |t-y| < Δ := ht.trans_le (min_le_right _ _)
    let B := {x : ℝ | cartPoint x t∈Bad}
    have hB : B.Finite := hFin t hte
    have hC : ContinuousOn (K t) Bᶜ := by
      intro x hx
      have hf : ContinuousAt (fun s : ℝ => cartPoint s t) x := by
        unfold cartPoint
        fun_prop
      have hx' : cartPoint x t∉Bad := hx
      have hH := hLoc t hte (cartPoint x t) hx' (cartPoint_im _ _)
      have hH' : ContinuousAt (fun s : ℝ => H (cartPoint s t)) x :=
        hH.tendsto.comp hf.tendsto
      have hz : cartPoint x t-pole ≠ 0 := norm_pos_iff.mp (hΔ.trans_le (hDen x t htΔ))
      exact (hH'.div (hf.sub continuousAt_const) hz).continuousWithinAt
    have hm0 : Measurable (K t) := hC.measurable_of_countable_compl (by simpa using hB.countable)
    exact hm0.aestronglyMeasurable
  have hBound : ∀ᶠ t in 𝓝 y, ∀ᵐ x : ℝ ∂volume,
      x∈Ι l r → ‖K t x‖ ≤ Δ⁻¹*m x := by
    filter_upwards [hN] with t ht
    have htE : |t-y| < e := ht.trans_le (min_le_left _ _)
    have htD : |t-y| < Δ := ht.trans_le (min_le_right _ _)
    filter_upwards [hCap t htE] with x hx
    intro hxI
    have hxC : x∈Icc l r := by
      simpa only [uIcc_of_le hlr] using (uIoc_subset_uIcc hxI)
    change ‖H (cartPoint x t)/(cartPoint x t-pole)‖ ≤ Δ⁻¹*m x
    rw [norm_div]
    calc
      _ ≤ ‖H (cartPoint x t)‖/Δ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hΔ (hDen x t htD)
      _ ≤ m x/Δ := div_le_div_of_nonneg_right (hx hxC) hΔ.le
      _ = _ := by rw [div_eq_mul_inv,mul_comm]
  have hAE : ∀ᵐ x : ℝ ∂volume, cartPoint x y∉Bad := by
    rw [ae_iff]
    simp only [not_not]
    exact (hFin y (by simpa only [sub_self,abs_zero] using he)).measure_zero volume
  have hLim : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun t => K t x) (𝓝 y) (𝓝 (K y x)) := by
    filter_upwards [hAE] with x hx
    have hc : ContinuousAt (fun t : ℝ => cartPoint x t) y := by unfold cartPoint; fun_prop
    have h0 := hLoc y (by simpa only [sub_self,abs_zero] using he) (cartPoint x y)
      hx (cartPoint_im _ _)
    have hDen0 : cartPoint x y-pole ≠ 0 :=
      norm_pos_iff.mp (hΔ.trans_le (hDen x y (by simpa only [sub_self,abs_zero] using hΔ)))
    exact ((h0.comp hc).div (hc.sub continuousAt_const) hDen0).tendsto
  have hResult : Tendsto flux (𝓝 y) (𝓝 (flux y)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => Δ⁻¹*m x)
      hm hBound (hInt.const_mul Δ⁻¹) (hLim.mono fun _ hx _ => hx)
  refine ⟨hResult,?_,?_⟩
  · intro sL sR hL hR
    simpa only [Function.comp_apply,sub_self] using (hResult.comp hL).sub (hResult.comp hR)
  · filter_upwards [hm,hBound] with t htM htB
    change IntervalIntegrable (K t) volume l r
    exact (hInt.const_mul Δ⁻¹).mono_fun' htM
      ((ae_restrict_iff' measurableSet_uIoc).2 htB)

end
end Nuttall.DeficitII
