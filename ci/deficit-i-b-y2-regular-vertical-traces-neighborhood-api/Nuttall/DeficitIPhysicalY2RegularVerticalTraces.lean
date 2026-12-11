import Nuttall.DeficitIPhysicalRegularVerticalLocalResidue
import Nuttall.DeficitIPhysicalRegularVerticalDetour
import Nuttall.DeficitIPhysicalY2RegularVerticalSplit
import Nuttall.DeficitIPhysicalMellinPolynomialAnalytic
import Nuttall.DeficitIPhysicalHomogeneousY

/-! Actual homogeneous Y2, with its full Mellin weight and upward
orientation, has ordinary west (+) and east (−) vertical traces.
This uses a finite detour plus the untouched, continuously shared tail. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory TruncatedDeformation HomogeneousRow
open Nuttall.DeficitI.SzegoPhysicalTube
open scoped Topology Interval
noncomputable section

theorem physicalY2_regular_upper_vertical_extensions
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b c η δ : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hη : 0 < η) (hδ : 0 < δ) (hAbove : b < c-η) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let F := fun z : ℂ => P.eval z*ω z
    let w₀ := cartPoint a c
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ∃ Yw Ye : ℂ → ℂ,
      ContinuousAt Yw w₀ ∧ ContinuousAt Ye w₀ ∧
      (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1) =ᶠ[𝓝[{z : ℂ | z.re < a}] w₀] Yw ∧
      (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1) =ᶠ[𝓝[{z : ℂ | a < z.re}] w₀] Ye ∧
      Yw w₀-Ye w₀=F w₀ := by
  intro X eps d P ω F w₀ hClear hg
  let U := physicalWeightLogDomain d
  have heps : 0 < eps := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) heps
  have hOpen : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hA : AnalyticOnNhd ℂ F U := physicalMellinPolynomial_analytic_right hq τ hX P
  have hF : DifferentiableOn ℂ F U := fun z hz => (hA z hz).differentiableAt.differentiableWithinAt
  have hBox : {z : ℂ | z.im ∈ Icc (c-η) (c+η) ∧ z.re ∈ Icc a (a+δ)} ⊆ U := by
    intro z hz
    exact hClear.trans_le (mul_le_mul_of_nonneg_left hz.2.1 hd.le)
  have hMid : c-η < w₀.im ∧ w₀.im < c+η := by
    change c-η < (cartPoint a c).im ∧ (cartPoint a c).im < c+η
    rw [cartPoint_im]
    constructor <;> linarith
  have hNear : ∀ᶠ z : ℂ in 𝓝 w₀, c-η < z.im ∧ z.im < c+η := by
    have ho : IsOpen {z : ℂ | c-η < z.im ∧ z.im < c+η} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    exact ho.mem_nhds hMid
  have hNearR : ∀ᶠ z : ℂ in 𝓝 w₀, z.re < a+δ := by
    have ho : IsOpen {z : ℂ | z.re < a+δ} := isOpen_lt Complex.continuous_re continuous_const
    apply ho.mem_nhds
    change (cartPoint a c).re < a+δ
    rw [cartPoint_re]
    linarith
  let T (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*
    (graphHorizontal (fun z => F z/(z-w)) (c-η) a (a+δ) -
     graphHorizontal (fun z => F z/(z-w)) (c+η) a (a+δ) +
     graphUpward (fun z => F z/(z-w)) (c-η) (c+η) (fun _ => a+δ) (fun _ => 0))
  let B (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*
    (∫ y in (Ioc (c-η) (c+η))ᶜ,
       physicalMomentDensity a b χ (deriv χ) P ω y / (physicalMomentPoint a b χ y-w))
  let Y (w : ℂ) := physicalHomogeneousY c₀ a b χ q τ d w 1
  let J (w : ℂ) := (2*(Real.pi:ℂ)*I)⁻¹*
     (∫ y in (c-η)..(c+η), F (cartPoint a y)/(cartPoint a y-w)*I)
  have hLocal :=
    physical_regular_vertical_local_residue (F:=F) hη hδ hOpen hF hBox
  have hT : ContinuousAt T w₀ :=
    physical_regular_vertical_detour_continuous hη hδ hF.continuousOn hBox
  have hB : ContinuousAt B w₀ :=
    continuousAt_const.mul (physicalY2_regular_vertical_tail_continuous hb hχ hends hη hg)
  have hF₀ : ContinuousAt F w₀ :=
    (hA w₀ (by change 128 < d*(cartPoint a c).re; rw [cartPoint_re]; exact hClear)).continuousAt
  have hSplit (w : ℂ) (hw : c-η < w.im) (hSide : w.re ≠ a) : Y w=J w+B w := by
    have hoff : w ∉ range (physicalMomentPoint a b χ) := by
      rintro ⟨y,hy⟩
      have hIy := congrArg Complex.im hy
      rw [physicalMomentPoint_im] at hIy
      have hnot : y ∉ Ioo (-b) b :=
        fun H => (not_lt_of_ge (le_of_lt (hAbove.trans (hw.trans_eq hIy.symm)))) H.2
      have hRe := congrArg Complex.re hy
      rw [physicalMomentPoint,if_neg hnot,cartPoint_re] at hRe
      exact hSide hRe.symm
    have hInt := physicalY2_integrable_off_contour hb hχ hends hg hoff
    rw [show Y w = physicalHomogeneousY c₀ a b χ q τ d w 1 from rfl,
      physicalHomogeneousY_second]
    exact physicalY2_regular_vertical_split hη hAbove hInt
  let W := {z : ℂ | z.re < a}
  let E := {z : ℂ | a < z.re}
  have hw : Y =ᶠ[𝓝[W] w₀] (fun z => T z+B z) := by
    filter_upwards [hNear.filter_mono (nhdsWithin_le_nhds (s:=W)), self_mem_nhdsWithin]
      with z hz hw
    rw [hSplit z hz.1 (ne_of_lt hw)]
    have hj : J z=T z := hLocal.1 z hw
    rw [hj]
  have he : Y =ᶠ[𝓝[E] w₀] (fun z => (T z-F z)+B z) := by
    filter_upwards [hNear.filter_mono (nhdsWithin_le_nhds (s:=E)),
      hNearR.filter_mono (nhdsWithin_le_nhds (s:=E)),self_mem_nhdsWithin] with z hz hzr he
    rw [hSplit z hz.1 (ne_of_gt he)]
    have hj : J z=T z-F z := hLocal.2 z hz.1 hz.2 he hzr
    rw [hj]
  exact ⟨(fun z => T z+B z),(fun z => (T z-F z)+B z),
    hT.add hB,(hT.sub hF₀).add hB,hw,he,by ring⟩

theorem physicalY2_regular_upper_vertical_traces
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b c η δ : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hη : 0 < η) (hδ : 0 < δ) (hAbove : b < c-η) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let F := fun z : ℂ => P.eval z*ω z
    let w₀ := cartPoint a c
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ∃ Yplus Yminus : ℂ,
      Tendsto (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1)
        (𝓝[{z : ℂ | z.re < a}] w₀) (𝓝 Yplus) ∧
      Tendsto (fun w => physicalHomogeneousY c₀ a b χ q τ d w 1)
        (𝓝[{z : ℂ | a < z.re}] w₀) (𝓝 Yminus) ∧
      Yplus-Yminus=F w₀ := by
  intro X eps d P ω F w₀ hClear hg
  obtain ⟨Yw,Ye,hcw,hce,hw,he,hDif⟩ :=
    physicalY2_regular_upper_vertical_extensions c₀ hq τ hX hb hχ hends
      hη hδ hAbove hClear hg
  have hTw : Tendsto Yw (𝓝 w₀) (𝓝 (Yw w₀)) := hcw
  have hTe : Tendsto Ye (𝓝 w₀) (𝓝 (Ye w₀)) := hce
  exact ⟨Yw w₀,Ye w₀,(hTw.mono_left nhdsWithin_le_nhds).congr' hw.symm,
    (hTe.mono_left nhdsWithin_le_nhds).congr' he.symm,hDif⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_upper_vertical_traces
#print axioms Nuttall.DeficitI.physicalY2_regular_upper_vertical_extensions
