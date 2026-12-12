import Nuttall.DeficitIPhysicalY2RegularCutDetourLocalContinuity
import Nuttall.DeficitIPhysicalMellinPolynomialAnalytic
import Nuttall.DeficitIActualKOrdinaryLiteralY2
import Nuttall.DeficitIPhysicalHomogeneousY

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open OuterLog SzegoPhysicalTube CurvedQuarterRoot
open scoped Topology Interval
noncomputable section

/-- The same actual regular-cut detour used for the verified Y₂ cap
also gives both ordinary full-filter limits, with the exact common
numerator difference. This specializes the existing analytic bank
extension, not an estimate of a new source. -/
theorem physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b c : ℝ} {χ χ'' : ℝ → ℝ}
    (hb : 0 < b) (hc : c ∈ Ioo (-b) b)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*χ c →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    let k := cartPoint (χ c) c
    let Y := fun w : ℂ => physicalHomogeneousY c₀ a b χ q τ d w 1
    let ω := scaledMellinWeight q τ d
    ∃ Yplus : ℂ, Tendsto Y (𝓝[betweenCuts a b χ] k) (𝓝 Yplus) ∧
      Tendsto Y (𝓝[rightPatch a b χ] k)
        (𝓝 (Yplus-(kernelPolynomial c₀).eval k*ω k)) := by
  intro X eps d hClear hg k Y ω
  let U := physicalWeightLogDomain d
  let P := kernelPolynomial c₀
  let z₀ := k
  have hd : 0 < d := by
    have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hzU : z₀ ∈ U := by change 128 < d*(cartPoint (χ c) c).re; rwa [cartPoint_re]
  let δ := (d*χ c-128)/(2*d)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hClear) (mul_pos (by norm_num) hd)
  let η₀ := min (c+b) (b-c)/2
  have hη₀ : 0 < η₀ := div_pos (lt_min (by linarith [hc.1]) (by linarith [hc.2])) (by norm_num)
  have hχc : ContinuousAt χ c :=
    (hχ c (Ioo_subset_Icc_self hc)).continuousAt (Icc_mem_nhds hc.1 hc.2)
  have hχnear : ∀ᶠ y in 𝓝 c, |χ y-χ c| < δ/4 := by
    have h : ContinuousAt (fun y => |χ y-χ c|) c := (hχc.sub continuousAt_const).abs
    have ht : Tendsto (fun y => |χ y-χ c|) (𝓝 c) (𝓝 (0:ℝ)) := by
      simpa only [sub_self,abs_zero] using h.tendsto
    exact ht.eventually (Iio_mem_nhds (by positivity : 0 < δ/4))
  obtain ⟨r,hr,hSmall⟩ := Metric.eventually_nhds_iff_ball.mp hχnear
  let η := min η₀ (r/2)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηLeft : η ≤ (c+b)/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hηRight : η ≤ (b-c)/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hLower : -b < c-η := by linarith [hc.1]
  have hUpper : c+η < b := by linarith [hc.2]
  have hInterior : Icc (c-η) (c+η) ⊆ Ioo (-b) b :=
    fun y hy => ⟨hLower.trans_le hy.1,hy.2.trans_lt hUpper⟩
  have hSmall' : ∀ y ∈ Icc (c-η) (c+η), |χ y-χ c| < δ/4 := by
    intro y hy
    apply hSmall y
    rw [Metric.mem_ball,Real.dist_eq]
    have hdist : |y-c| ≤ η := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact hdist.trans_lt ((min_le_right η₀ (r/2)).trans_lt (by linarith))
  have hF : AnalyticOnNhd ℂ (fun z => P.eval z * ω z) U :=
    physicalMellinPolynomial_analytic_right hq τ hX P
  have hFace : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧ z.re ∈ Icc (χ z.im) (χ z.im+δ)} ⊆ U := by
    intro z hz
    have hdev := (abs_lt.mp (hSmall' _ hz.1)).1
    have hEq : d*δ = (d*χ c-128)/2 := by
      unfold δ
      field_simp
    have hχlo : χ c-δ/4 < z.re := (by linarith : χ c-δ/4 < χ z.im).trans_le hz.2.1
    have hmul := mul_lt_mul_of_pos_left hχlo hd
    change 128 < d*z.re
    nlinarith [hEq]
  obtain ⟨V,hV,hV₀,hT⟩ := physical_regular_cut_detour_analytic_of_local_continuity hη hδ
    (hχ.mono (hInterior.trans Ioo_subset_Icc_self)) (hDerivCont.mono hInterior)
    hSmall' hF.continuousOn hFace
  obtain ⟨s,hs,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (physicalY2_regular_cut_detour_clearance hη hδ hSmall')
  let W := V ∩ U ∩ ball z₀ s
  have hW : IsOpen W := (hV.inter hU).inter Metric.isOpen_ball
  have hkW : k∈W := ⟨⟨hV₀,hzU⟩,mem_ball_self hs⟩
  have hWU : W⊆U := fun _ hz => hz.1.2
  have hWV : W⊆V := fun _ hz => hz.1.1
  have hBand : W⊆{w : ℂ | |w.im-c| < η/2 ∧ w.re < χ w.im+δ} := by
    intro w hw
    have H := hball w hw.2
    exact ⟨H.1,H.2.1⟩
  let l := c-η
  let r := c+η
  let Q := fun y => χ y+δ
  let K := fun (w z : ℂ) => P.eval z*ω z/(z-w)
  let N := (2*(Real.pi:ℂ)*I)⁻¹
  let T := fun w : ℂ => N*(graphHorizontal (K w) l (χ l) (Q l) -
    graphHorizontal (K w) r (χ r) (Q r) + graphUpward (K w) l r Q (deriv χ))
  let C := fun w : ℂ => N*(∫ y in (Ioc l r)ᶜ,
    physicalMomentDensity a b χ (deriv χ) P ω y/(physicalMomentPoint a b χ y-w))
  let E := fun w : ℂ => T w+C w
  have hT' : AnalyticOnNhd ℂ T W := hT.mono hWV
  obtain ⟨hE,hEm,hYa,hYb⟩ := physicalY2_regular_cut_full_bank_extensions hη hδ
    hLower hUpper hχ hEnds (fun y hy => hDeriv y (hInterior hy))
    (hDerivCont.mono hInterior) (fun y hy => hSecond y (hInterior (Ioo_subset_Icc_self hy)))
    hU hWU hBand hF hFace hg hT'
  have hReorder : (fun w => (T w-P.eval w*ω w)+C w) = fun w => E w-P.eval w*ω w := by
    funext w
    unfold E
    ring
  have hEm' : AnalyticOnNhd ℂ (fun w => E w-P.eval w*ω w) W := by
    change AnalyticOnNhd ℂ (fun w => (T w-P.eval w*ω w)+C w) W at hEm
    rwa [hReorder] at hEm
  have hZ : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) W := fun _ _ => analyticAt_const
  have H := actual_K_ordinary_literal_Y2_of_full_extensions (E:=E) (C:=fun _ => 0)
    hEnds hW hkW hE hEm' hZ
    (fun w hw hW hOff => by simpa only [E,add_zero] using hYa w hw hW hOff)
    (fun w hw hW hOff => by
      have H' := hYb w hw hW hOff
      change _=(T w-P.eval w*ω w)+C w at H'
      rw [show (T w-P.eval w*ω w)+C w=E w-P.eval w*ω w from congrFun hReorder w] at H'
      simpa only [add_zero] using H')
  refine ⟨E k,?_⟩
  simpa only [Y,physicalHomogeneousY_second,P,add_zero] using H

/-- Compatibility: the restricted proof only uses the local continuity. -/
theorem physical_homogeneousY₂_regular_cut_ordinary_limits
    {n q : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b c : ℝ} {χ χ'' : ℝ → ℝ}
    (hb : 0 < b) (hc : c ∈ Ioo (-b) b)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    128 < d*χ c →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    let k := cartPoint (χ c) c
    let Y := fun w : ℂ => physicalHomogeneousY c₀ a b χ q τ d w 1
    let ω := scaledMellinWeight q τ d
    ∃ Yplus : ℂ, Tendsto Y (𝓝[betweenCuts a b χ] k) (𝓝 Yplus) ∧
      Tendsto Y (𝓝[rightPatch a b χ] k)
        (𝓝 (Yplus-(kernelPolynomial c₀).eval k*ω k)) := by
  exact physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity (a:=a) (b:=b) (c:=c)
    (χ:=χ) (χ'':=χ'') hq c₀ τ hX hb hc hχ hEnds hDeriv hDerivCont hSecond

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_regular_cut_ordinary_limits

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity
