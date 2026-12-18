import Nuttall.DeficitIActualAuxiliaryAiryModelAngle
import Nuttall.DeficitIActualStrictDiskOldSourceClearance
import Nuttall.DeficitIActualStoppedHPositiveModelAxisRegularAnalytic
import Nuttall.DeficitIActualStoppedHUpperSortedObliqueBanksOfPhysicalData
import Nuttall.DeficitIActualStoppedHLowerSortedObliqueBanksOfPhysicalData
import Nuttall.DeficitIPhysicalVerticalY2LocalEnvelope

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 5500000 in
/-- The three literal auxiliary model-axis labels have common strict
sorted banks, from their actual physical points and the finite
augmented event calendar. No bank limits are assumed. -/
theorem actual_stopped_H_auxiliary_model_axes_sorted_banks_of_physical_data
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ L' : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax Ls M dlo dhi dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {U Lc : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) U Q.R Q.S dlo dhi Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Lc Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z))
    {dlo' dhi' : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L' tip) Q.R Q.S
      (dlo' tip) (dhi' tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hSameU : (D true).Z=DU.Z) (hSameL : (D false).Z=DL.Z)
    (hF : ∀ tip z, F tip z=L' tip (z-(E tip).chart.tip))
    (hTip : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hRad : ∀ t, (E t).ρ=ρ)
    (hGap : ∀ tip, 2*ρ≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ<b) (hM : 1≤M)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hDhi : ∀ tip, 0<dhi' tip) (hC₁ : ∀ tip, 2*dhi' tip≤Q.C₁)
    (hClip : Q.C₁*ρ≤Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hχd : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M₀)
    (tip : Bool) (bank : Option Bool)
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi y : ℝ}
    (hy : y∈Ioo lo hi) (Y : Set ℝ) (hEvent : y∉Y)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ y∈Ioo lo hi, StrictMono (fun e => X e y)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let w := cartPoint (X i y) y
    let Ax := d8InternalAiryUnitAxis (D tip)
      (actualInternalAiryDirection (actualAuxAiryDirection bank)) Q.C₁ (E tip).ρ
    w∈Ax → (E tip).chart.tip.im∈Y →
    (∀ z∈Ax, ‖z-(E tip).chart.tip‖=(E tip).ρ → z.im∈Y) →
    (∀ z∈Ax, z∈curvedCut b χ → z.im∈Y) →
    (∀ e z, z∈Ax → z∈actualOriginalVerticalDiskPiece E e → z.im∈Y) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
      phaseWithRoot a u h R lam ε (DU.Z l) (curvedRoot a b χ (DU.Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ z∈(⋃ e, d8AugmentedHeightParentCarrier E M₀ RR D Q.C₁ b χ e),
      z.im∈Ioo lo hi → ∃ e, z.re=X e z.im) →
    (bank=none → ∀ k : Fin 2, AnalyticAt ℂ (fun z => (H z).ofLp k) w) ∧
    (∀ k : Fin 2, ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X i z.im}] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X i z.im<z.re}] w) (𝓝 v)) := by
  intro ε d ell H w Ax hMem hTipY hCircY hKY hVY HT HS hClear hInt hPhase hFibres
  have hT (tip : Bool) : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> simp [sideSign]
  have hTU : (E true).chart.tip=cartPoint a b := hT true
  have hTL : (E false).chart.tip=cartPoint a (-b) := hT false
  have hBall (tip : Bool) : (E tip).ρ≤Q.R := by rw [hRad]; linarith only [hρ,hρR]
  obtain ⟨s,hs,hsS,hw,hFv,hFvS,hW,hD,hO,hIm,hK,hV⟩ :=
    actual_regular_auxiliary_Airy_axis_physical_admission E Q F F₁ F₂ L'
      (fun t => (D t).Z₁) D C tip bank Y (hBall tip) (hDhi tip) (hC₁ tip)
      (by rw [hRad]; exact hClip) (by rw [hRad]; exact hGap tip)
      ((hRad (!tip)).trans (hRad tip).symm) (by rw [hRad]; exact hρb)
      (by rw [hT,cartPoint_im]) hTipY hCircY hKY hVY w hMem
      (by simpa only [w,cartPoint_im] using hEvent)
  have hOff := actual_strict_disk_off_old_source_of_K_and_short_clearance E tip (hT tip) (hOut tip)
    (by rw [hRad]; exact hρb) hD hEnds hK (hV tip)
  have hwY : w.im∈Ioo lo hi := by simpa only [w,cartPoint_im] using hy
  have hwX : w.re=X i w.im := by simp only [w,cartPoint_re,cartPoint_im]
  have hPosQ : 0≤Q.S := hs.le.trans hsS.le
  have hPhaseExp (l : ℂ) (hl : l∈closedBall (0:ℂ) Q.S ∩ slitPlane) :
      phaseWithRoot a u h R lam ε (DU.Z l) (curvedRoot a b χ (DU.Z l))=
        -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l) := by
    rw [hPhase l hl,Complex.cpow_def_of_ne_zero (Complex.mem_slitPlane_iff_arg.mp hl.2).2,
      mul_comm (Complex.log l) (3/2:ℂ)]
  cases bank with
  | none =>
    have hPoint : w=if tip then DU.Z (s:ℂ) else DL.Z (s:ℂ) := by
      change w=(D tip).Z ((1:ℂ)*(s:ℂ)) at hw
      rw [one_mul] at hw
      cases tip
      · simpa only [hSameL,Bool.false_eq_true,if_false] using hw
      · simpa only [hSameU,if_true] using hw
    have hAna : ∀ k : Fin 2, AnalyticAt ℂ (fun z => (H z).ofLp k) w :=
      actual_stopped_H_positive_model_axis_regular_analytic E Q F F₁ F₂ hq τ hX c DU DL
        CU CL hInv hTip hRad hb hu hρ hρb (by linarith only [hM]) hρR hρS hSmall hdhi hμ hAxis hAngle
        hχ hEnds hRight tip hs hsS hPoint hD hOff HT HS hClear hInt hPhase
    refine ⟨fun _ => hAna,fun k => ?_⟩
    have hA := (hAna k).continuousAt.tendsto
    exact ⟨_,hA.mono_left nhdsWithin_le_nhds,hA.mono_left nhdsWithin_le_nhds⟩
  | some bank =>
    refine ⟨fun he => (Option.some_ne_none _ he).elim,?_⟩
    obtain ⟨hSL,hArg⟩ := actual_auxiliary_oblique_model_argument bank hs hFv
    have hTcut : (E tip).chart.tip∈curvedCut b χ := by
      rw [hT]
      cases tip
      · change (cartPoint a (-b)).im∈Icc (-b) b ∧ (cartPoint a (-b)).re=χ (cartPoint a (-b)).im
        rw [cartPoint_im,cartPoint_re,hEnds.1]
        exact ⟨⟨le_rfl,by linarith [hb]⟩,rfl⟩
      · change (cartPoint a b).im∈Icc (-b) b ∧ (cartPoint a b).re=χ (cartPoint a b).im
        rw [cartPoint_im,cartPoint_re,hEnds.2]
        exact ⟨⟨by linarith [hb],le_rfl⟩,rfl⟩
    have hTube : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
      change infDist w (curvedCut b χ)<M*ρ
      have hI := infDist_le_dist_of_mem (x:=w) hTcut
      rw [dist_eq_norm] at hI
      have hA := hI.trans_lt hD
      rw [hRad] at hA
      nlinarith only [hA,mul_nonneg (sub_nonneg.mpr hM) hρ.le]
    have hStrict : 128<d*w.re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
        (HT.tube_disk_pointwise w hTube w (mem_closedBall_self hρ.le)).1
    cases tip
    · have hReflect : cartPoint a b=conj (cartPoint a (-b)) := by
        apply Complex.ext <;> simp [cartPoint_re,cartPoint_im,Complex.conj_re,Complex.conj_im]
      have hWR : conj w∈ball (cartPoint a b) Q.R := by
        rw [hTL] at hW
        rw [hReflect,mem_ball,dist_eq_norm,←map_sub,Complex.norm_conj]
        simpa only [mem_ball,dist_eq_norm] using hW
      obtain ⟨hUF,hUM⟩ := actual_auxiliary_lower_reflected_model_admission CU CL hInv
        (ball_subset_closedBall (by simpa only [hTL] using hW)) hFvS
      have hUS : F true (conj w)∈slitPlane := by
        rw [hUF,Complex.mem_slitPlane_iff]
        rcases Complex.mem_slitPlane_iff.mp hSL with hR|hI
        · exact Or.inl (by simpa only [Complex.conj_re] using hR)
        · exact Or.inr (by simpa only [Complex.conj_im,neg_ne_zero] using hI)
      have hUK : conj w∉curvedCut b χ := by
        intro hh
        apply hK
        have hym : -(w.im)∈Icc (-b) b := by simpa only [Complex.conj_im] using hh.1
        have hy' : w.im∈Icc (-b) b := ⟨by linarith [hym.2],by linarith [hym.1]⟩
        exact ⟨hy',by simpa only [Complex.conj_re,Complex.conj_im,hEven _ hy'] using hh.2⟩
      have hUOff : conj w∉range (physicalMomentPoint a b χ) := by
        rw [physicalMomentPoint_range_eq hEnds]
        rintro (hc|hr)
        · exact hUK hc
        · apply hOff
          rw [physicalMomentPoint_range_eq hEnds]
          right
          refine ⟨by simpa only [Complex.conj_re] using hr.1,?_⟩
          rcases hr.2 with hh | hh
          · have hCIm : -(w.im) ≤ -b := by
              simpa only [Complex.conj_im] using hh
            exact Or.inr (neg_le_neg_iff.mp hCIm)
          · have hCIm : b ≤ -(w.im) := by
              simpa only [Complex.conj_im] using hh
            exact Or.inl (by linarith only [hCIm])
      exact actual_stopped_H_lower_sorted_oblique_banks_of_physical_data E Q F F₁ F₂ hq τ hX
        a b u h R lam ρ χ c DU CU CL hInv hu hρ.le hWR hUM hUS hρR hρS hD hO
        hUK hUOff hIm hEven hDegree bank hArg hTL (hRad false) M₀ RR D hSameL (hC₁ false)
        (hDhi false) (hBall false) hPosQ (hF false) hFvS X i hwY hwX hCont hOrd
        HT HS hClear hStrict
        (physical_density_integrable_conjugate_coefficients c (fun y hy => hEven y (Ioo_subset_Icc_self hy)) hχd hInt)
        hPhaseExp hFibres
    · have hWT : w∈ball (cartPoint a b) Q.R := hTU ▸ hW
      exact actual_stopped_H_upper_sorted_oblique_banks_of_physical_data E Q F F₁ F₂ hq τ hX
        a b u h R lam ρ χ c ell DU CU hu hρ.le hWT hFvS hSL hρR hρS hD hO hK hOff hIm bank hArg
        M₀ RR D (hC₁ true) (hDhi true) (hBall true) hPosQ (hF true) hFvS X i hwY hwX hCont hOrd
        HT HS hClear hStrict hInt hPhaseExp hFibres

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_auxiliary_model_axes_sorted_banks_of_physical_data
