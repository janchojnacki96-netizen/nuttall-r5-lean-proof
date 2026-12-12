import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks
import Nuttall.DeficitIActualUpperKOrdinaryWedgeInactive
import Nuttall.DeficitIActualUpperKOrdinaryModelImBanks
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensCommonCollar LensHorizontalOverlap JumpAlgebra
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Complete true ordinary K-bank compensation at any regular height
in the strict actual upper axis band and inside the upper disk. The
angle/wedge and two raw Y₂ limits are now derived from the same chart
slice and source density, not extra limit hypotheses. -/
theorem actual_stopped_H_upper_K_axis_strip_common_ordinary
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hy : y∈Ioo (-b) b)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ)
    {F₁ F₂ Lc : ℂ→ℂ} {dlo dhi : ℝ} {χ'' : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    (hSameAxis : ∀ r∈Icc Q.t₀ Q.t₁, graphPoint χ (D.Z (-(r:ℂ))).im = D.Z (-(r:ℂ)))
    (hAxisCut : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (hY : y∈Ioo (min (D.Z (-(Q.t₀:ℂ))).im (D.Z (-(Q.t₁:ℂ))).im)
      (max (D.Z (-(Q.t₀:ℂ))).im (D.Z (-(Q.t₁:ℂ))).im))
    (hMeas : Measurable χ) (hDχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχC₁ : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hDχ' : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hTip : (E true).chart.tip=cartPoint a b) (hRad : (E true).ρ=ρ)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ‖k-(E true).chart.tip‖<(E true).ρ →
    (E false).ρ<‖k-(E false).chart.tip‖ →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k H ℓW ℓE hdEq hDA hRC hIn hOut hInt
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqr) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hAxisY : y∈axisHeights Q D.Z := by
    rw [C.axisHeights_eq_uIcc]
    exact Ioo_subset_Icc_self hY
  obtain ⟨r,hr,hrY⟩ := hAxisY
  have hr0 : 0<r := Q.t₀_pos.trans_le hr.1
  have hModel : (-(r:ℂ))∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hr0.le]
    exact (hr.2.trans_lt Q.t₁_lt_S).le
  have hk : k=D.Z (-(r:ℂ)) := by
    have h := hSameAxis r hr
    change (D.Z (-(r:ℂ))).im = y at hrY
    rw [hrY] at h
    calc
      k = graphPoint χ y := by
        change cartPoint (χ y) y = graphPoint χ y
        simp only [cartPoint,graphPoint,mul_comm I (y:ℂ)]
      _ = D.Z (-(r:ℂ)) := h
  have hModelEq : F true k= -(r:ℂ) := by
    rw [hk]
    exact C.right _ hModel
  have hRe : (F true k).re<0 := by simpa only [hModelEq,Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr hr0
  have hIm : (F true k).im=0 := by simp only [hModelEq,Complex.neg_im,Complex.ofReal_im,neg_zero]
  have hNear : ‖k-cartPoint a b‖<ρ := by simpa only [hTip,hRad] using hIn
  have hKball : k∈closedBall (cartPoint a b) Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hNear.le.trans (by linarith only [hρR,hρ])
  have hkpos : 0<‖k-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro hh'
    have heq := sub_eq_zero.mp hh'
    have he := congrArg Complex.im heq
    rw [show k.im=y from cartPoint_im _ _,cartPoint_im] at he
    exact hy.2.ne he
  have hFc : ContinuousAt (F true) k := (C.forward _ hKball).1.continuousAt
  obtain ⟨hW,hE⟩ := actual_upper_K_model_Im_ordinary_banks C hSameAxis HS.graph.graph_cont hy hY
  obtain ⟨hw,he,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFc hRe hIm hW hE
  obtain ⟨hSW,hSE⟩ := actual_upper_K_wedge_inactive_ordinary_banks D C hρ hdhi hρR hρS hSmall hAxisCut
    hkpos hNear.le hw he
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨Y₀,hYP,hYM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits hq coef τ hX hb hy
    hMeas HS.graph.graph_cont hEnds hDχ hχC₁ hDχ' hClear hInt
  exact actual_stopped_H_upper_K_common_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS
    hu hh hb ha hb₂ hDegree hRight hy Y₀ E Q F hdEq hDA hRC hFc hRe hIm hIn hOut hW hE hSW hSE hYP hYM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_K_axis_strip_common_ordinary
