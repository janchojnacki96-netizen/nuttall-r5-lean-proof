import Nuttall.DeficitIPhysicalY2RegularCutBound
import Nuttall.DeficitIPhysicalY2RegularCutDetourLocalContinuity
import Nuttall.DeficitIPhysicalMellinPolynomialAnalytic
import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIPhysicalHomogeneousY

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open OuterLog SzegoPhysicalTube
open scoped Topology Interval
noncomputable section

/-- Fixed q and the original coefficient vector: the literal homogeneous
Cauchy row is bounded on both sides of every strict interior, right-Mellin
regular point of K. Neither a positive distance from K for the target nor
a new weight is assumed. -/
theorem physical_homogeneousY₂_regular_cut_locally_bounded_of_local_continuity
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
    ∃ M : ℝ, ∀ᶠ w in 𝓝 (cartPoint (χ c) c),
      w.re ≠ χ w.im → ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  intro X eps d hClear hg
  let U := physicalWeightLogDomain d
  let P := kernelPolynomial c₀
  let ω := scaledMellinWeight q τ d
  let z₀ := cartPoint (χ c) c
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
  obtain ⟨M,hM⟩ := physicalY2_regular_cut_locally_bounded hη hδ hLower hUpper
    (fun y hy => hDeriv y (hInterior hy)) (hDerivCont.mono hInterior)
    (fun y hy => hSecond y (hInterior (Ioo_subset_Icc_self hy))) hU (hV.inter hU)
    inter_subset_right ⟨hV₀,hzU⟩ hF hFace hg (hT.mono inter_subset_left)
  refine ⟨M,?_⟩
  filter_upwards [hM,physicalY2_regular_cut_detour_clearance hη hδ hSmall'] with w hMw hw
  change |w.im-c| < η/2 ∧ w.re < χ w.im+δ ∧ _ at hw
  intro hNe
  have hwI : w.im ∈ Ioo (-b) b := by
    rcases abs_lt.mp hw.1 with ⟨hwl,hwr⟩
    exact hInterior ⟨by linarith,by linarith⟩
  have hoff : w ∉ range (physicalMomentPoint a b χ) := by
    rintro ⟨y,hy⟩
    have him : y = w.im := by simpa only [physicalMomentPoint_im] using congrArg Complex.im hy
    subst y
    have hre := congrArg Complex.re hy
    rw [physicalMomentPoint,if_pos hwI,cartPoint_re] at hre
    exact hNe hre.symm
  have hRow := physicalY2_integrable_off_contour hb hχ hEnds hg hoff
  simpa only [physicalHomogeneousY_second] using hMw hw.1.le hw.2.1 hNe hRow

/-- Compatibility: the restricted proof only uses the local continuity. -/
theorem physical_homogeneousY₂_regular_cut_locally_bounded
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
    ∃ M : ℝ, ∀ᶠ w in 𝓝 (cartPoint (χ c) c),
      w.re ≠ χ w.im → ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ M := by
  exact physical_homogeneousY₂_regular_cut_locally_bounded_of_local_continuity (a:=a) (b:=b) (c:=c)
    (χ:=χ) (χ'':=χ'') hq c₀ τ hX hb hc hχ hEnds hDeriv hDerivCont hSecond

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_regular_cut_locally_bounded

#print axioms Nuttall.DeficitI.physical_homogeneousY₂_regular_cut_locally_bounded_of_local_continuity
