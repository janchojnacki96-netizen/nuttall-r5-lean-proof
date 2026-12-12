import Nuttall.DeficitIActualUpperPAnalyticOffInternal
import Nuttall.DeficitIActualInternalAiryInterfacesReflection

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix ComplexConjugate
noncomputable section

private theorem actual_original_source_off_conj
    {a b : ℝ} {χ : ℝ→ℝ} (he : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ t∈Icc (-b) b, χ (-t)=χ t) {z : ℂ}
    (hz : z∉range (physicalMomentPoint a b χ)) :
    conj z∉range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq he] at hz ⊢
  intro h
  apply hz
  rcases h with hk|hr
  · left
    have hi : -z.im∈Icc (-b) b := by simpa only [Complex.conj_im] using hk.1
    have hi' : z.im∈Icc (-b) b := ⟨by linarith only [hi.2],by linarith only [hi.1]⟩
    refine ⟨hi',?_⟩
    have he' : z.re=χ (-z.im) := by simpa only [Complex.conj_re,Complex.conj_im] using hk.2
    rw [hEven _ hi'] at he'
    exact he'
  · right
    refine ⟨by simpa only [Complex.conj_re] using hr.1,?_⟩
    have he' : -z.im≤ -b ∨ b≤ -z.im := by simpa only [Complex.conj_im] using hr.2
    rcases he' with h'|h'
    · exact Or.inr (by linarith only [h'])
    · exact Or.inl (by linarith only [h'])

private theorem actual_chart_disk_model_admitted
    {Q : Scales} {A z : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ ρ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) (hρ : 0 < ρ)
    (hR : 2*ρ ≤ Q.R) (hS : Q.U*(2*ρ) ≤ Q.S) (hz : z∈ball A ρ) :
    F z∈ball (0:ℂ) Q.S := by
  have hR₀ : ρ ≤ Q.R := by linarith only [hρ,hR]
  have hSpos : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hA₀ := C.right 0 (mem_closedBall_self hSpos.le)
  rw [C.zero] at hA₀
  have hzR : z∈closedBall A Q.R := (ball_subset_closedBall.trans (closedBall_subset_closedBall hR₀)) hz
  have hAR : A∈closedBall A Q.R := mem_closedBall_self (hρ.le.trans hR₀)
  have hB := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (C.forward x hx).1.hasDerivWithinAt)
    (fun x hx => (C.forward x hx).2.1) (convex_closedBall A Q.R) hAR hzR
  rw [hA₀,sub_zero] at hB
  rw [mem_ball,dist_zero_right]
  have hdist : ‖z-A‖ < 2*ρ := by
    rw [mem_ball,dist_eq_norm] at hz
    linarith only [hz,hρ]
  exact hB.trans_lt ((mul_lt_mul_of_pos_left hdist Q.U_pos).trans_le hS)

set_option maxHeartbeats 3600000 in
/-- Actual ordinary analyticity on either disk away from the original
source and the corresponding true internal Airy interfaces. The lower
case reflects only the same physical upper P; S is that of the same
homogeneous row c and normalization ell at the unreflected point. -/
theorem actual_stopped_H_both_disks_analytic_off_original_and_internal
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam δ Kmax ρ M Xr L dloU dhiU dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {Lu Ll : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu Q.R Q.S dloU dhiU Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hFU : F true = fun z => Lu (z-cartPoint a b))
    (hFL : F false = fun z => Ll (z-cartPoint a (-b)))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ Q.C₁) (hCL : 2*dhiL ≤ Q.C₁)
    (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S) (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re) (hOutSmall : Q.K*(2*ρ)<μ/Q.V)
    (hCut : Q.C₁*ρ < Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (tip : Bool) {w : ℂ} (hIm : w.im≠0) (hSrc : w∉range (physicalMomentPoint a b χ))
    (hIn : ‖w-(E tip).chart.tip‖ < (E tip).ρ)
    (hOther : (E (!tip)).ρ < ‖w-(E (!tip)).chart.tip‖)
    (hBad : if tip then w∉d8InternalAirySectorInterfaces DU Q.C₁ ρ
      else w∉d8InternalAirySectorInterfaces DL Q.C₁ ρ) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    AnalyticAt ℂ (fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro ε d HT HS ha hInt
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hTipK (t : Bool) : (E t).chart.tip∈curvedCut b χ := by
    rw [hTip]
    cases t
    · exact ⟨by simp only [Bool.false_eq_true,if_false,cartPoint_im]; exact ⟨le_rfl,by linarith only [hb]⟩,
        by simp [cartPoint_re,cartPoint_im,hEnds.1]⟩
    · exact ⟨by simp only [if_true,cartPoint_im]; exact ⟨by linarith only [hb],le_rfl⟩,
        by simp [cartPoint_re,cartPoint_im,hEnds.2]⟩
  have hTub : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ) < M*ρ
    have hN := infDist_le_dist_of_mem (x:=w) (hTipK tip)
    rw [dist_eq_norm] at hN
    have he : (E tip).ρ < M*ρ := by
      rw [hRadius]
      simpa only [one_mul] using (mul_lt_mul_of_pos_right hM hρ)
    exact (hN.trans_lt hIn).trans he
  have hClear : 128 < d*w.re := by
    have hT := (HT.tube_disk_pointwise w hTub w (mem_closedBall_self hρ.le)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hT
  have hS (tag : Option Bool) := actual_mellin_fixed_lensRow_entry_analyticAt_nonreal_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hb hu HS.graph.graph_cont hEnds hRight
    hSrc hIm tag ell ha hClear hInt
  have hRs : ρ ≤ Q.R := by linarith only [hρ,hρR]
  have hSs : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hCaps (v : ℂ) (hw : v∈ball (cartPoint a b) ρ)
      (hBad : v∉d8InternalAirySectorInterfaces DU Q.C₁ ρ)
      (hOff : v∉range (physicalMomentPoint a b χ)) (hi : v.im≠0) (hc : 128 < d*v.re) :=
    actual_upper_P_analytic_and_unit_off_original_and_internal (q:=(q:ℝ))
      (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) Q DU CU hFU hqR hd hρ hdhiU hCU
      HT HS hw (actual_chart_disk_model_admitted CU hρ hρR hρS hw) hBad hb hu hRight hOff hi hc
      hρR hρS hSmall hμ hAxis hOutSmall
  cases tip
  · have hw : w∈ball (cartPoint a (-b)) ρ := by
      simpa only [hTip,hRadius,Bool.false_eq_true,if_false,mem_ball,dist_eq_norm] using hIn
    have hm := actual_chart_disk_model_admitted CL hρ hρR hρS hw
    have hwU : conj w∈ball (cartPoint a b) ρ := by
      have hc : conj (cartPoint a (-b)) = cartPoint a b := by
        apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
      rw [mem_ball,dist_eq_norm,← hc,← map_sub,Complex.norm_conj]
      simpa only [mem_ball,dist_eq_norm] using hw
    have hBadU : conj w∉d8InternalAirySectorInterfaces DU Q.C₁ ρ := by
      exact (actual_internalAiry_sectorInterfaces_conj_iff DU DL
        (by apply Complex.ext <;> simp [cartPoint_re,cartPoint_im])
        (by simpa only [min_self] using hCut) hInv hSs hSs w).not.mp hBad
    have hOffU := actual_original_source_off_conj hEnds hEven hSrc
    have hImU : (conj w).im≠0 := by simpa using hIm
    have hClearU : 128 < d*(conj w).re := by simpa only [Complex.conj_re] using hClear
    obtain ⟨hP,hU⟩ := hCaps _ hwU hBadU hOffU hImU hClearU
    have hG := d8ActualModel_sector_guards_of_offInternalInterfaces DL hρ hdhiL hCL hRs hSs.le
      (ball_subset_closedBall hw) (by simpa only [hFL] using ball_subset_closedBall hm) hBad
    have hG' : F false w∈slitPlane ∧ (F false w).arg≠0 ∧
        (F false w).arg≠2*Real.pi/3 ∧ (F false w).arg≠ -(2*Real.pi/3) := by
      simpa only [hFL] using hG
    exact actualStoppedH_lower_entry_analyticAt_of_reflected_P E Q F q p a b u h R lam d ε ρ χ c ell
      ((CL.forward w (ball_subset_closedBall (ball_subset_ball hRs hw))).1.continuousAt)
      hG'.1 hG'.2.2.1 hG'.2.2.2 hIn hOther (hS _) j hP hU
  · have hw : w∈ball (cartPoint a b) ρ := by
      simpa only [hTip,hRadius,if_true,mem_ball,dist_eq_norm] using hIn
    have hm := actual_chart_disk_model_admitted CU hρ hρR hρS hw
    obtain ⟨hP,hU⟩ := hCaps _ hw hBad hSrc hIm hClear
    have hG := d8ActualModel_sector_guards_of_offInternalInterfaces DU hρ hdhiU hCU hRs hSs.le
      (ball_subset_closedBall hw) (by simpa only [hFU] using ball_subset_closedBall hm) hBad
    have hG' : F true w∈slitPlane ∧ (F true w).arg≠0 ∧
        (F true w).arg≠2*Real.pi/3 ∧ (F true w).arg≠ -(2*Real.pi/3) := by
      simpa only [hFU] using hG
    exact actualStoppedH_upper_entry_analyticAt_of_actual_P E Q F q p a b u h R lam d ε ρ χ c ell
      ((CU.forward w (ball_subset_closedBall (ball_subset_ball hRs hw))).1.continuousAt)
      hG'.1 hG'.2.2.1 hG'.2.2.2 hIn hOther (hS _) j hP hU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_both_disks_analytic_off_original_and_internal
