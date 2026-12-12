import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIActualKExteriorCommonOrdinaryH
import Nuttall.DeficitIActualUpperKNegativeAxisPTwoBanks
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog OuterModel SzegoLocalTubeBound JumpAlgebra
open Airy Airy.Saddle PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open scoped Topology Matrix
noncomputable section

private theorem d8k_tendsto_vecMul
    {l : Filter ℂ} {f : ℂ→Row2} {F : ℂ→Mat} {x : Row2} {M : Mat}
    (hf : Tendsto f l (𝓝 x)) (hF : Tendsto F l (𝓝 M)) :
    Tendsto (fun z => f z ᵥ* F z) l (𝓝 (x ᵥ* M)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact (((tendsto_pi_nhds.mp hf) 0).mul ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hF) 0)) j)).add
    (((tendsto_pi_nhds.mp hf) 1).mul ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hF) 1)) j))

/-- The same weighted right jump cancels in S·P⁻¹ on both ordinary
physical filters. Used with literal upper and lower P bank data. -/
theorem d8ActualK_common_weighted_S_P_limits
    {ℓW ℓE : Filter ℂ} {SW SE : ℂ→Row2} {P : ℂ→Mat} {Sp Sm : Row2} {Pp Pm J : Mat}
    (hSp : Tendsto SW ℓW (𝓝 Sp)) (hSm : Tendsto SE ℓE (𝓝 Sm))
    (hPp : Tendsto P ℓW (𝓝 Pp)) (hPm : Tendsto P ℓE (𝓝 Pm))
    (hSJ : Sp=Sm ᵥ* J) (hPJ' : Pp=Pm*J)
    (hPd : Pp.det≠0) (hMd : Pm.det≠0) :
    ∃ H₀ : Row2, Tendsto (fun z => SW z ᵥ* (P z)⁻¹) ℓW (𝓝 H₀) ∧
      Tendsto (fun z => SE z ᵥ* (P z)⁻¹) ℓE (𝓝 H₀) := by
  have hIp : Pp*Pp⁻¹=1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPd)
  have hImat : Pm⁻¹*Pm=1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMd)
  have hIJ : J*Pp⁻¹=Pm⁻¹ := by
    calc
      _ = (Pm⁻¹*Pm)*J*Pp⁻¹ := by rw [hImat,one_mul]
      _ = Pm⁻¹*((Pm*J)*Pp⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [←hPJ',hIp,mul_one]
  have hSame : Sp ᵥ* Pp⁻¹=Sm ᵥ* Pm⁻¹ := by
    rw [hSJ,Matrix.vecMul_vecMul,hIJ]
  have hPpi : Tendsto (fun z => (P z)⁻¹) ℓW (𝓝 Pp⁻¹) :=
    (physical_matrix_inverse_continuousAt hPd).tendsto.comp hPp
  have hPmi : Tendsto (fun z => (P z)⁻¹) ℓE (𝓝 Pm⁻¹) :=
    (physical_matrix_inverse_continuousAt hMd).tendsto.comp hPm
  have hW := d8k_tendsto_vecMul hSp hPpi
  rw [hSame] at hW
  exact ⟨_,hW,d8k_tendsto_vecMul hSm hPmi⟩

set_option maxHeartbeats 1400000 in
/-- At a genuine upper in-disk K point, the two same-coefficient
ordinary values of the literal stopped H have a common limit.
Both selected tags are derived from the negative-axis approach;
the total selector value on artificial K is not asserted. -/
theorem actual_stopped_H_upper_K_common_ordinary_banks
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hy : y∈Ioo (-b) b) (Y₂plus : ℂ)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let Y := physicalHomogeneousY coef a b χ q τ d
    let ω := scaledMellinWeight q τ d
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ContinuousAt (F true) k → (F true k).re<0 → (F true k).im=0 →
    ‖k-(E true).chart.tip‖<(E true).ρ →
    (E false).ρ<‖k-(E false).chart.tip‖ →
    (∀ᶠ z in ℓW, 0<(F true z).im) →
    (∀ᶠ z in ℓE, (F true z).im<0) →
    (∀ᶠ z in ℓW, ¬ physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) z) →
    (∀ᶠ z in ℓE, ¬ physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) z) →
    Tendsto (fun w=>Y w 1) ℓW (𝓝 Y₂plus) →
    Tendsto (fun w=>Y w 1) ℓE (𝓝 (Y₂plus-(kernelPolynomial coef).eval k*ω k)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k Y ω H ℓW ℓE hdEq hDA hRC hFc hRe hIm hIn hOther hW hE hSW hSE hYP hYM
  have HS' : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  obtain ⟨_,Sp,Sm,hSp,hSm,hSJ⟩ := actual_K_exterior_and_raw_ordinary_banks
    (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS hu hh hb ha hb₂ hDegree hRight hy Y₂plus
      hdEq hDA hRC hYP hYM
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let P := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ
  obtain ⟨Pp,Pm,hPp,hPm,hPJ,hPd,hMd⟩ := actual_upper_K_negative_axis_P_two_banks
    (φ:=φ) hqR hd HS' hy (hRight y hy) hClear hFc hRe hIm hW hE hSW hSE
  let J : Mat := core (Complex.exp (weightLog d k))
  have hPJ' : Pp=Pm*J := hPJ
  have hSJ' : Sp=Sm ᵥ* J := hSJ
  obtain ⟨H₀,HW,HE⟩ := d8ActualK_common_weighted_S_P_limits hSp hSm hPp hPm hSJ' hPJ' hPd hMd
  have hInN : ∀ᶠ z : ℂ in 𝓝 k, ‖z-(E true).chart.tip‖<(E true).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hIn)
  have hOutN : ∀ᶠ z : ℂ in 𝓝 k, (E false).ρ<‖z-(E false).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds hOther)
  obtain ⟨hAW,hAE,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFc hRe hIm hW hE
  have hLW : ∀ᶠ z in ℓW, endpointCircleLensRegion true (F true z)=some true := by
    filter_upwards [hAW.eventually (Ioi_mem_nhds (show 2*Real.pi/3 < Real.pi by linarith [Real.pi_pos]))]
      with z hz
    simp only [endpointCircleLensRegion,if_pos (show 2*Real.pi/3 < (F true z).arg from hz)] <;> rfl
  have hLE : ∀ᶠ z in ℓE, endpointCircleLensRegion true (F true z)=some false := by
    filter_upwards [hAE.eventually (Iio_mem_nhds (show -Real.pi < -(2*Real.pi/3) by linarith [Real.pi_pos]))]
      with z hz
    have hz' : (F true z).arg < -(2*Real.pi/3) := hz
    have hp : ¬ 2*Real.pi/3 < (F true z).arg := by linarith [Real.pi_pos]
    simp only [endpointCircleLensRegion,if_neg hp,if_pos hz'] <;> rfl
  have hTr {ℓ : Filter ℂ} {tag : Option Bool} (hℓ : ℓ≤𝓝 k)
      (hTag : ∀ᶠ z in ℓ, endpointCircleLensRegion true (F true z)=tag) :
      (fun z => physicalMellinLensRow tag q p a b u h R lam d ε χ coef ell z ᵥ* (P z)⁻¹)
        =ᶠ[ℓ] fun z => (H z).ofLp := by
    filter_upwards [hInN.filter_mono hℓ,hOutN.filter_mono hℓ,hTag] with z hzIn hzOut hzTag
    change _ = (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp
    rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ coef ell true hzIn hzOut.le]
    change _ = physicalMellinLensRow (endpointCircleLensRegion true (F true z))
      q p a b u h R lam d ε χ coef ell z ᵥ* (P z)⁻¹
    rw [hzTag]
  exact ⟨H₀,HW.congr' (hTr nhdsWithin_le_nhds hLW),HE.congr' (hTr nhdsWithin_le_nhds hLE)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_K_common_ordinary_banks

#print axioms Nuttall.DeficitI.d8ActualK_common_weighted_S_P_limits
