import Nuttall.DeficitIPhysicalUpperVerticalGSum
import Nuttall.DeficitIActualStoppedHPositiveAxisPoint
import Nuttall.DeficitIActualD7UpperPositiveAxisAnalyticUnit
import Nuttall.DeficitIActualInternalAiryAxisClippedParam
import Nuttall.DeficitIActualOutgoingVerticalChartRadiusSq
import Nuttall.DeficitIMellinActualFixedLabelSAnalytic

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  LensCommonCollar LensPhysicalOrientation PhysicalCutClearance LensHorizontalOverlap HomogeneousRow
  OuterLog LowerEndpointGraph PhysicalPhaseAdapter SzegoLocalTubeBound SzegoPhysicalTube VerticalRoot
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 5500000 in
/-- At a genuine regular positive-model axis in either physical disk,
the literal stopped H is analytic there, not merely equal to a
completed branch off the axis. Reflected P is evaluated in the same
canonical upper chart; S remains the original physical row. -/
theorem actual_stopped_H_positive_model_axis_regular_analytic
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax L M dlo dhi dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {U Lc : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) U Q.R Q.S dlo dhi Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Lc Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z))
    (hTip : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hRad : ∀ t, (E t).ρ=ρ)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ<b) (hM : 0<M)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (tip : Bool) {t : ℝ} (ht : 0<t) (htS : t<Q.S) {w : ℂ} :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let wU := DU.Z (t:ℂ)
    (w = if tip then wU else DL.Z (t:ℂ)) →
    ‖w-(E tip).chart.tip‖<(E tip).ρ →
    w∉range (physicalMomentPoint a b χ) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro ε d ell φ wU hw hDisk hOff HT HS hClear hDensity hPhase
  let A := cartPoint a b
  have hParam : (t:ℂ)∈ball (0:ℂ) Q.S := by
    rw [mem_ball,dist_zero_right,Complex.norm_of_nonneg ht.le]
    exact htS
  have hParamC := ball_subset_closedBall hParam
  have hU : wU∈ball A Q.R := (DU.right _ hParamC).1
  have hFU : F true wU=(t:ℂ) := CU.right _ hParamC
  have hFU' : F true wU∈ball (0:ℂ) Q.S := hFU.symm ▸ hParam
  have hFUP : 0<(F true wU).re := by simpa only [hFU,Complex.ofReal_re] using ht
  have hOld : (F true wU).arg=0 := by
    exact Complex.arg_eq_zero_iff.mpr ⟨hFUP.le,by rw [hFU]; exact Complex.ofReal_im _⟩
  have hLU : DL.Z (t:ℂ)=conj wU := by simpa only [Complex.conj_ofReal,wU] using hInv (t:ℂ) hParam
  have hUpper : (if tip then w else conj w) = wU := by
    cases tip
    · have hwL : w=DL.Z (t:ℂ) := hw
      simp only [if_false,Bool.false_eq_true,hwL,hLU,Complex.conj_conj]
    · exact hw
  have hAUpper : (E true).chart.tip=A := by simpa only [sideSign,if_true,one_mul,A] using hTip true
  have hALower : (E false).chart.tip=conj A := by
    have he := hTip false
    simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at he
    rw [he]
    apply Complex.ext <;> simp [A,cartPoint_re,cartPoint_im,Complex.conj_re,Complex.conj_im]
  have hDist : ‖wU-A‖=‖w-(E tip).chart.tip‖ := by
    cases tip
    · have h : w=conj wU := (show w=DL.Z (t:ℂ) from hw).trans hLU
      rw [h,hALower,← map_sub,Complex.norm_conj]
    · rw [show w=wU from hw,hAUpper]
  have hRho : ‖wU-A‖<ρ := by rw [hDist,←hRad tip]; exact hDisk
  have hImU : b<wU.im := by
    have hh := CU.model_horizontal_signed_height_lt
      (mem_closedBall_self (ht.le.trans htS.le)) hParamC (by simp)
      (show (0:ℂ).re<(t:ℂ).re by simpa using ht)
    simpa only [CU.zero,cartPoint_im,one_mul,wU] using hh
  have hInner : 0<‖wU-A‖ := norm_pos_iff.mpr (fun he => by
    have hw' : wU=A := sub_eq_zero.mp he
    have tmp : A.im=b := cartPoint_im a b
    rw [hw',tmp] at hImU
    exact lt_irrefl _ hImU)
  have hK : wU∉curvedCut b χ := fun he => (not_le_of_gt hImU) he.1.2
  have hU0 : A∈curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧ (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hEnds.2]
    exact ⟨⟨by linarith [hb],le_rfl⟩,rfl⟩
  have hU0Tube : A∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist A (curvedCut b χ)<M*ρ
    have he : infDist A (curvedCut b χ) ≤ dist A A := infDist_le_dist_of_mem hU0
    rw [dist_self] at he
    exact he.trans_lt (mul_pos hM hρ)
  have hClearU : 128<d*wU.re := by
    have hw' : wU∈closedBall A ρ := by rw [mem_closedBall,dist_eq_norm]; exact hRho.le
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      (HT.tube_disk_pointwise A hU0Tube wU hw').1
  have hClearW : 128<d*w.re := by
    cases tip
    · have he : w=conj wU := (show w=DL.Z (t:ℂ) from hw).trans hLU
      simpa only [he,Complex.conj_re] using hClearU
    · simpa only [show w=wU from hw] using hClearU
  have hIm : w.im≠0 := by
    cases tip
    · have he : w=conj wU := (show w=DL.Z (t:ℂ) from hw).trans hLU
      rw [he,Complex.conj_im,neg_ne_zero]
      exact (hb.trans hImU).ne'
    · rw [show w=wU from hw]
      exact (hb.trans hImU).ne'
  have hOther : (E (!tip)).ρ<‖w-(E (!tip)).chart.tip‖ := by
    rw [hRad]
    have hh : ρ < wU.im+b := by linarith only [hρb,hImU,hb]
    cases tip
    · have he : w=conj wU := (show w=DL.Z (t:ℂ) from hw).trans hLU
      simp only [Bool.not_false,hAUpper,he]
      have hI : (conj wU-A).im=-(wU.im+b) := by simp [Complex.sub_im,A,cartPoint_im] <;> ring
      exact hh.trans_le (by
        have hEq : |(conj wU-A).im|=wU.im+b := by
          rw [hI,abs_neg,abs_of_pos (by linarith only [hImU,hb])]
        rw [←hEq]
        exact Complex.abs_im_le_norm _)
    · simp only [Bool.not_true,hALower,show w=wU from hw]
      have hI : (wU-conj A).im=wU.im+b := by simp [Complex.sub_im,A,cartPoint_im] <;> ring
      exact hh.trans_le (by rw [←hI]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hFW : F tip w=(t:ℂ) := by
    cases tip
    · rw [show w=DL.Z (t:ℂ) from hw]
      exact CL.right _ hParamC
    · rw [show w=wU from hw]
      exact hFU
  have hCF : ContinuousAt (F tip) w := by
    cases tip
    · rw [show w=DL.Z (t:ℂ) from hw]
      exact (CL.forward _ (ball_subset_closedBall (DL.right _ hParamC).1)).1.continuousAt
    · rw [show w=wU from hw]
      exact (CU.forward _ (ball_subset_closedBall hU)).1.continuousAt
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hTrueNeg (s : ℝ) (hs : s∈Ioo 0 (2*ρ))
      (_ : ‖F true (cartPoint a b+s•I)‖=‖F true wU‖) :
      (F true (cartPoint a b+s•I)).arg<0 := by
    have hp := actual_outgoing_vertical_chart_regular_radius_packet
      (tip:=true) CU hρ hρR hρS hμ hAxis hAngle s hs
    have hi : (F true (cartPoint a b+s•I)).im<0 := by
      simpa only [sideSign,if_true,one_mul,Complex.real_smul] using hp.2.2.1
    exact Complex.arg_neg_iff.mpr hi
  obtain ⟨hP,hUnit⟩ := actualD7UpperCircleValue_old_positive_axis_analytic_unit Q F F₁ F₂ q
    a b u h R lam d ε ρ χ DU CU hq hd hρ.le hdhi HT HS hU hFU' hOld hFUP hK hClearU
    hInner hRho hρR hρS hSmall hTrueNeg hPhase
  have hS := actual_mellin_fixed_lensRow_entry_analyticAt_nonreal_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hb hu hχ hEnds hRight hOff hIm none ell
    hClear hClearW hDensity
  exact actual_stopped_H_positive_axis_analytic_of_actual_P E Q F q p a b u h R lam d ε ρ χ c ell
    tip hCF (by simpa only [hFW,Complex.ofReal_re] using ht) hDisk hOther hS
    (by simpa only [hUpper] using hP) (by simpa only [hUpper] using hUnit)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_positive_model_axis_regular_analytic
