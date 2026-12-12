import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks
import Nuttall.DeficitIActualLowerKReflectedPTwoBanks

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog OuterModel SzegoLocalTubeBound JumpAlgebra
open Airy Airy.Saddle PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot OuterReflection
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Literal lower K same-row common limits. Only the model P is
reflected; the lower raw S inputs are computed directly with the
unchanged Mellin coefficients and phase normalization. -/
theorem actual_stopped_H_lower_K_common_ordinary_banks
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hy : y∈Ioo (-b) b) (Y₂plus : ℂ)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let Y := physicalHomogeneousY coef a b χ q τ d
    let ω := scaledMellinWeight q τ d
    let km := cartPoint (χ (-y)) (-y)
    let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ContinuousAt (F false) k → (F false k).re<0 → (F false k).im=0 →
    ‖k-(E false).chart.tip‖<(E false).ρ →
    (E true).ρ<‖k-(E true).chart.tip‖ →
    (∀ᶠ z in ℓW, (F false z).im<0) →
    (∀ᶠ z in ℓE, 0<(F false z).im) →
    (∃ Pp Pm : Mat, Tendsto PU (𝓝[betweenCuts a b χ] km) (𝓝 Pp) ∧
      Tendsto PU (𝓝[rightPatch a b χ] km) (𝓝 Pm) ∧
      Pp=Pm*d7WeightedCore (Complex.exp (weightLog d km)) ∧ Pp.det≠0 ∧ Pm.det≠0) →
    Tendsto (fun w=>Y w 1) ℓW (𝓝 Y₂plus) →
    Tendsto (fun w=>Y w 1) ℓE (𝓝 (Y₂plus-(kernelPolynomial coef).eval k*ω k)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k Y ω km φ PU H ℓW ℓE hdEq hDA hRC hFc hRe hIm hIn hOther hW hE hPU hYP hYM
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128≤d*χ y := hDA.trans (mul_le_mul_of_nonneg_left (hRight y hy).le hd.le)
  obtain ⟨_,Sp,Sm,hSp,hSm,hSJ⟩ := actual_K_exterior_and_raw_ordinary_banks
    (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS hu hh hb ha hb₂ hDegree hRight hy Y₂plus
      hdEq hDA hRC hYP hYM
  let P := lowerParametrixReflection PU
  obtain ⟨Pp,Pm,hPp,hPm,hPJ,hPd,hMd⟩ :=
    actual_lower_K_reflected_P_two_ordinary_banks (q:=(q:ℝ)) (ρ:=ρ) (a:=a) (F:=F true) (φ:=φ)
      hd hy hEven hClear hPU
  let J : Mat := core (Complex.exp (weightLog d k))
  have hPJ' : Pp=Pm*J := hPJ
  obtain ⟨H₀,HW,HE⟩ :=
    d8ActualK_common_weighted_S_P_limits hSp hSm hPp hPm hSJ hPJ' hPd hMd
  let Fu : ℂ→ℂ := fun z => conj (F false z)
  have hFu : ContinuousAt Fu k := Complex.continuous_conj.continuousAt.comp hFc
  have hFuRe : (Fu k).re<0 := by simpa only [Fu,Complex.conj_re] using hRe
  have hFuIm : (Fu k).im=0 := by simp [Fu,hIm]
  have hFuW : ∀ᶠ z in ℓW, 0<(Fu z).im := hW.mono fun z hz => by
    simpa only [Fu,Complex.conj_im] using neg_pos.mpr hz
  have hFuE : ∀ᶠ z in ℓE, (Fu z).im<0 := hE.mono fun z hz => by
    simpa only [Fu,Complex.conj_im] using neg_lt_zero.mpr hz
  obtain ⟨hAW,hAE,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks (a:=a)
    hFu hFuRe hFuIm hFuW hFuE
  have hBack (z : ℂ) (hz : (F false z).im≠0) : (Fu z).arg= -(F false z).arg := by
    have hn : (F false z).arg≠Real.pi := fun hp => hz (Complex.arg_eq_pi_iff.mp hp).2
    simp only [Fu,Complex.arg_conj,if_neg hn]
  have hLW : ∀ᶠ z in ℓW, endpointCircleLensRegion false (F false z)=some true := by
    filter_upwards [hAW.eventually (Ioi_mem_nhds (show 2*Real.pi/3 < Real.pi by linarith [Real.pi_pos])),hW]
      with z hz hzi
    change 2*Real.pi/3 < (Fu z).arg at hz
    rw [hBack z hzi.ne] at hz
    have hne : ¬ 2*Real.pi/3 < (F false z).arg := by linarith [Real.pi_pos]
    have hneg : (F false z).arg< -(2*Real.pi/3) := by linarith only [hz]
    simp only [endpointCircleLensRegion,if_neg hne,if_pos hneg] <;> rfl
  have hLE : ∀ᶠ z in ℓE, endpointCircleLensRegion false (F false z)=some false := by
    filter_upwards [hAE.eventually (Iio_mem_nhds (show -Real.pi < -(2*Real.pi/3) by linarith [Real.pi_pos])),hE]
      with z hz hzi
    change (Fu z).arg < -(2*Real.pi/3) at hz
    rw [hBack z hzi.ne'] at hz
    have hp : 2*Real.pi/3 < (F false z).arg := by linarith only [hz]
    simp only [endpointCircleLensRegion,if_pos hp] <;> rfl
  have hInN : ∀ᶠ z : ℂ in 𝓝 k, ‖z-(E false).chart.tip‖<(E false).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOutN : ∀ᶠ z : ℂ in 𝓝 k, (E true).ρ<‖z-(E true).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  have hTr {ℓ : Filter ℂ} {tag : Option Bool} (hℓ : ℓ≤𝓝 k)
      (hTag : ∀ᶠ z in ℓ, endpointCircleLensRegion false (F false z)=tag) :
      (fun z => physicalMellinLensRow tag q p a b u h R lam d ε χ coef ell z ᵥ* (P z)⁻¹)
        =ᶠ[ℓ] fun z => (H z).ofLp := by
    filter_upwards [hInN.filter_mono hℓ,hOutN.filter_mono hℓ,hTag] with z hzIn hzOut hzTag
    change _ = (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp
    rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ coef ell false hzIn hzOut.le]
    change _ = physicalMellinLensRow (endpointCircleLensRegion false (F false z))
      q p a b u h R lam d ε χ coef ell z ᵥ* (P z)⁻¹
    rw [hzTag]
  exact ⟨H₀,HW.congr' (hTr nhdsWithin_le_nhds hLW),HE.congr' (hTr nhdsWithin_le_nhds hLE)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_lower_K_common_ordinary_banks
