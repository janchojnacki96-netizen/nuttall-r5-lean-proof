import Nuttall.DeficitISzegoInfinity
import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitIOuterModel

/-! Infinity of the same physical scalar Szegő factor and outer model with
B42 (possibly nonconvex) data. The exponent estimate uses only the weighted
source L¹ norm and the distant target gap, never derivative bounds at infinity. -/
namespace Nuttall.DeficitI.SzegoLocalInfinity
open Complex Set Filter MeasureTheory Metric Bornology
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra
open scoped Matrix Interval ENNReal Topology Asymptotics
noncomputable section

variable {a b M L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}

private theorem localSzego_arc_continuousOn {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    ContinuousOn (fun y : ℝ => cartPoint (χ y) y) (Icc (-b) b) := by
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

private theorem localWeightedNumerator_integrable
    (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) :
    IntervalIntegrable (szegoWeightedNumerator a b χ χ' g) volume (-b) b := by
  let S (y : ℝ) := cartPoint (χ y) y
  let N := curvedCauchyNumerator a b χ χ'
  let Ψ := szegoWeightedNumerator a b χ χ' g
  let J := Ioo (-b) b
  have hh : -b ≤ b := by linarith only [D.graph.height_pos]
  have hN : IntegrableOn N J volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hh (by finiteness) (by finiteness)).mp
      D.numerator_intervalIntegrable
  have hS : ContinuousOn S J := by
    unfold S cartPoint J
    exact (Complex.continuous_ofReal.comp_continuousOn (D.graph.graph_cont.mono Ioo_subset_Icc_self)).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have cut {y : ℝ} (hy : y ∈ J) : S y ∈ U :=
    D.cut_subset ((by
      change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
        (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
      rw [cartPoint_im,cartPoint_re]
      exact ⟨⟨hy.1.le,hy.2.le⟩,rfl⟩))
  have hG : ContinuousOn (fun y => g (S y)) J :=
    D.analytic.continuousOn.comp hS (fun _ hy => D.tube_subset (cut hy))
  have hbd : ∀ᵐ y ∂volume.restrict J, ‖g (S y)‖ ≤ G := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    exact D.value_bound _ (cut hy)
  have hi : IntervalIntegrable Ψ volume (-b) b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hh (by finiteness) (by finiteness)).mpr
    have H := hN.mul_bdd (hG.aestronglyMeasurable measurableSet_Ioo) hbd
    have He : Ψ = fun y => N y*g (S y) := by
      funext y
      exact mul_comm _ _
    rwa [He]
  exact hi

theorem localSzegoExponent_sub_infinity_eventually_le (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : ℂ in cocompact ℂ,
      ‖szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g‖ ≤ B/‖w‖ := by
  let S (y : ℝ) := cartPoint (χ y) y
  let W := szegoWeightedNumerator a b χ χ' g
  let T (w : ℂ) := curvedRoot a b χ w
  let c : ℂ := 2*(Real.pi:ℂ)*I
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J
  let B := ‖cartPoint a b+cartPoint a (-b)‖+‖cartPoint a b*cartPoint a (-b)‖
  have hle : -b ≤ b := by linarith only [D.graph.height_pos]
  have hWi : Integrable W μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp
      (localWeightedNumerator_integrable D)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (localSzego_arc_continuousOn D.graph.graph_cont)
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨by linarith [D.graph.height_pos],D.graph.height_pos.le⟩)
  have hMass : 0 ≤ ∫ y, ‖W y‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨2*(B+R)*(∫ y, ‖W y‖ ∂μ)/‖c‖,by dsimp [B]; positivity,?_⟩
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, 2*R+1 ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hLarge,curvedRoot_sub_id_eventually_bounded D.graph] with w hw hT
  have hwp : 0 < ‖w‖ := by linarith only [hw,hR₀]
  let F (y : ℝ) := W y/(S y-w)
  have hGap (y : ℝ) (hy : y ∈ J) : ‖w‖/2 ≤ ‖S y-w‖ := by
    have H := norm_sub_le (S y-w) (S y)
    rw [show (S y-w)-S y = -w by ring,norm_neg] at H
    have H' := hR y (Ioo_subset_Icc_self hy)
    linarith only [H,H',hw]
  have hDen (y : ℝ) (hy : y ∈ J) : S y-w ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos hwp).trans_le (hGap y hy)).ne'
  have hSc : ContinuousOn S J := (localSzego_arc_continuousOn D.graph.graph_cont).mono Ioo_subset_Icc_self
  have hInv : ContinuousOn (fun y => (S y-w)⁻¹) J :=
    (hSc.sub continuousOn_const).inv₀ hDen
  have hm : AEStronglyMeasurable F μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def] using
      hWi.aestronglyMeasurable.mul (hInv.aestronglyMeasurable measurableSet_Ioo)
  have hF : Integrable F μ := by
    refine (hWi.norm.div_const (‖w‖/2)).mono' hm ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    rw [show ‖F y‖ = ‖W y‖/‖S y-w‖ from norm_div _ _]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hwp) (hGap y hy)
  have hEF (y : ℝ) : g (S y)*curvedPlusDensity a b χ χ' w y = F y := by
    simp only [F,W,szegoWeightedNumerator,curvedPlusDensity,curvedCauchyNumerator,S,
      mul_inv_rev,div_eq_mul_inv]
    ring
  have he : szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g =
      (∫ y, T w*F y+W y ∂μ)/c := by
    unfold szegoExponent szegoExponentInfinity
    change T w*((∫ y in (-b)..b, g (S y)*curvedPlusDensity a b χ χ' w y)/c)
      - (-(∫ y in (-b)..b, W y)/c) = _
    simp_rw [hEF,intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo]
    rw [integral_add (hF.const_mul _) hWi,integral_const_mul]
    ring
  have hBounds : ∀ᵐ y ∂μ, ‖T w*F y+W y‖ ≤
      (2*(B+R)/‖w‖)*‖W y‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    have he : T w*F y+W y = ((T w-w+S y)/(S y-w))*W y := by
      unfold F
      field_simp [hDen y hy]
      ring
    have hTop : ‖T w-w+S y‖ ≤ B+R :=
      (norm_add_le _ _).trans (add_le_add hT (hR y (Ioo_subset_Icc_self hy)))
    rw [he,norm_mul,norm_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ ‖T w-w+S y‖/(‖w‖/2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hwp) (hGap y hy)
      _ ≤ (B+R)/(‖w‖/2) := div_le_div_of_nonneg_right hTop (half_pos hwp).le
      _ = _ := by ring
  have hI : ‖∫ y, T w*F y+W y ∂μ‖ ≤ 2*(B+R)*(∫ y, ‖W y‖ ∂μ)/‖w‖ := calc
    _ ≤ ∫ y, (2*(B+R)/‖w‖)*‖W y‖ ∂μ :=
      norm_integral_le_of_norm_le (hWi.norm.const_mul _) hBounds
    _ = _ := by rw [integral_const_mul]; ring
  rw [he,norm_div]
  exact (div_le_div_of_nonneg_right hI (norm_nonneg _)).trans_eq (by ring)

/-- Quantitative first error for D, with no restriction on the
direction of approach to infinity. -/
theorem localSzegoFunction_sub_infinity_isBigO (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) :
    (fun w : ℂ => szegoFunction a b χ χ' g w - szegoInfinity a b χ χ' g)
      =O[cocompact ℂ] (fun w : ℂ => w⁻¹) := by
  obtain ⟨B,hB,hErr⟩ := localSzegoExponent_sub_infinity_eventually_le D
  let dLim := szegoInfinity a b χ χ' g
  let E (w : ℂ) := szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g
  refine Asymptotics.IsBigO.of_bound (2*‖dLim‖*B) ?_
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, max 1 B ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hLarge,hErr] with w hw hE
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hw)
  have hb : ‖E w‖ ≤ 1 := hE.trans ((div_le_one hw₀).mpr ((le_max_right _ _).trans hw))
  have he : szegoFunction a b χ χ' g w-dLim = dLim*(Complex.exp (E w)-1) := by
    unfold szegoFunction dLim szegoInfinity E
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero (szegoExponentInfinity a b χ χ' g)]
  change ‖szegoFunction a b χ χ' g w-dLim‖ ≤ _
  rw [he,norm_mul,norm_inv]
  calc
    _ ≤ ‖dLim‖*(2*‖E w‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hb) (norm_nonneg _)
    _ ≤ ‖dLim‖*(2*(B/‖w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

theorem localSzegoFunction_tendsto_infinity (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) :
    Tendsto (szegoFunction a b χ χ' g) (cocompact ℂ) (𝓝 (szegoInfinity a b χ χ' g)) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have H := (localSzegoFunction_sub_infinity_isBigO D).trans_tendsto hi
  simpa only [sub_add_cancel,zero_add] using H.add (tendsto_const_nhds (x := szegoInfinity a b χ χ' g))

/-- Far from the compact region between the cuts the root is principal.
In particular, no assumption that the *target* lies in the Mellin guard is used. -/
theorem curvedGamma_tendsto_one (D : SzegoData a b M L 1 χ χ' (fun z : ℂ => z) univ) :
    Tendsto (curvedGamma a b χ) (cocompact ℂ) (𝓝 1) := by
  let S := {z : ℂ | z.re ∈ Icc a (max a M) ∧ z.im ∈ Icc (-b) b}
  have hS : IsCompact S := by
    change IsCompact ((fun z : ℂ => (z.re,z.im)) ⁻¹' (Icc a (max a M) ×ˢ Icc (-b) b))
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have heq : curvedGamma a b χ =ᶠ[cocompact ℂ]
      (fun w => principalQuarter (cutRatio a b w)) := by
    filter_upwards [hS.compl_mem_cocompact] with w hw
    apply gamma_outside_cuts D.height_pos
    · intro h
      exact hw ⟨⟨h.1.ge,h.1.le.trans (le_max_left _ _)⟩,Ioo_subset_Icc_self h.2⟩
    · intro h
      exact hw ⟨⟨h.2.1.le,h.2.2.le.trans ((D.graph_value _ h.1).2.trans
         (le_max_right _ _))⟩,Ioo_subset_Icc_self h.1⟩
  have hinv : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hden (z : ℂ) : ∀ᶠ w in cocompact ℂ, w ≠ z :=
    (isCompact_singleton (x := z)).compl_mem_cocompact
  have hrat : Tendsto (cutRatio a b) (cocompact ℂ) (𝓝 1) := by
    have htop : Tendsto (fun w => 1-cartPoint a b * w⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (hinv.const_mul (cartPoint a b)).const_sub (1:ℂ)
    have hbot : Tendsto (fun w => 1-cartPoint a (-b) * w⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using (hinv.const_mul (cartPoint a (-b))).const_sub (1:ℂ)
    have H := htop.div hbot one_ne_zero
    rw [div_one] at H
    apply H.congr'
    filter_upwards [hden 0,hden (cartPoint a (-b))] with w hw hw'
    simp only [cutRatio,Pi.div_apply]
    rw [show 1-cartPoint a b*w⁻¹ = (w-cartPoint a b)*w⁻¹ by
      rw [sub_mul,mul_inv_cancel₀ hw],
      show 1-cartPoint a (-b)*w⁻¹ = (w-cartPoint a (-b))*w⁻¹ by
      rw [sub_mul,mul_inv_cancel₀ hw] ]
    field_simp
  have hQ : ContinuousAt principalQuarter (1:ℂ) :=
    ((Complex.hasDerivAt_log (z := (1:ℂ)) (by simp [Complex.slitPlane])).continuousAt.div_const _).cexp
  simpa [principalQuarter] using (hQ.tendsto.comp hrat).congr' heq.symm

theorem localOuterModel_and_inverse_tendsto_one
    (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W) :
    let dLim := szegoInfinity a b χ χ' g
    let d := szegoFunction a b χ χ' g
    let γ := curvedGamma a b χ
    Tendsto (fun w => outerModel dLim (γ w) (d w)) (cocompact ℂ) (𝓝 1) ∧
    Tendsto (fun w => outerModelInv dLim (γ w) (d w)) (cocompact ℂ) (𝓝 1) := by
  dsimp only
  let dLim := szegoInfinity a b χ χ' g
  let d := szegoFunction a b χ χ' g
  let γ := curvedGamma a b χ
  have hd₀ : dLim ≠ 0 := szegoInfinity_ne_zero _ _ _ _ _
  have hd : Tendsto d (cocompact ℂ) (𝓝 dLim) := localSzegoFunction_tendsto_infinity D
  have hγ : Tendsto γ (cocompact ℂ) (𝓝 1) := curvedGamma_tendsto_one D.graph
  have hG : ∀ {f : ℂ → ℂ} {z : ℂ}, z ≠ 0 →
      Tendsto f (cocompact ℂ) (𝓝 z) →
      Tendsto (fun w => gauge (f w)) (cocompact ℂ) (𝓝 (gauge z)) := by
    intro f z hz hf
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gauge]
    all_goals first | exact hf | exact hf.inv₀ hz
  have hGi : ∀ {f : ℂ → ℂ} {z : ℂ}, z ≠ 0 →
      Tendsto f (cocompact ℂ) (𝓝 z) →
      Tendsto (fun w => gaugeInv (f w)) (cocompact ℂ) (𝓝 (gaugeInv z)) := by
    intro f z hz hf
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [gaugeInv]
    all_goals first | exact hf | exact hf.inv₀ hz
  have ho : ∀ {f : ℂ → ℂ}, Tendsto f (cocompact ℂ) (𝓝 1) →
      Tendsto (fun w => outer0 (f w)) (cocompact ℂ) (𝓝 1) := by
    intro f hf
    have H := ((tendsto_const_nhds (x := outerBasis)).mul
      (hGi one_ne_zero hf)).mul (tendsto_const_nhds (x := outerBasisInv))
    change Tendsto (fun w => outer0 (f w)) (cocompact ℂ) (𝓝 (outer0 1)) at H
    simpa only [outer0_one] using H
  have hdiag : gaugeInv dLim * gauge dLim = 1 := by
    exact (gauge_inverse dLim hd₀).2
  constructor
  · have H := ((tendsto_const_nhds (x := gaugeInv dLim)).mul (ho hγ)).mul (hG hd₀ hd)
    simpa only [outerModel,Pi.mul_apply,mul_one,hdiag] using H
  · have H := ((hGi hd₀ hd).mul (ho (by simpa only [inv_one] using hγ.inv₀ one_ne_zero))).mul
      (tendsto_const_nhds (x := gauge dLim))
    simpa only [outerModelInv,Pi.mul_apply,mul_one,hdiag] using H

end
end Nuttall.DeficitI.SzegoLocalInfinity

#print axioms Nuttall.DeficitI.SzegoLocalInfinity.localSzegoExponent_sub_infinity_eventually_le
#print axioms Nuttall.DeficitI.SzegoLocalInfinity.localSzegoFunction_sub_infinity_isBigO
#print axioms Nuttall.DeficitI.SzegoLocalInfinity.localSzegoFunction_tendsto_infinity
#print axioms Nuttall.DeficitI.SzegoLocalInfinity.curvedGamma_tendsto_one
#print axioms Nuttall.DeficitI.SzegoLocalInfinity.localOuterModel_and_inverse_tendsto_one
