import Nuttall.DeficitIActualStoppedHBothDisksAnalyticOffInternal
import Nuttall.DeficitIIFirstModePhysicalUpperDiskRowAnalytic
import Nuttall.DeficitIIFirstModeLowerDiskRowAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix ComplexConjugate
noncomputable section

/-- Both literal stopped disk germs off the original source and native
interfaces, keeping the same signed source and reflecting only P. -/
theorem firstMode_stopped_H_both_disks_analytic_off_internal
    (stop : D10ActualStoppedContour) (F₁ F₂ : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ)
    {a b u h R lam d ε ρ M Xr L η B G dloU dhiU dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {Lu Ll : ℂ→ℂ} {W : Set ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu stop.Q.R stop.Q.S dloU dhiU stop.Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll stop.Q.R stop.Q.S dloL dhiL stop.Q.K)
    (CU : Chart stop.Q (cartPoint a b) (stop.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart stop.Q (cartPoint a (-b)) (stop.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hFU : stop.F true = fun z => Lu (z-cartPoint a b))
    (hFL : stop.F false = fun z => Ll (z-cartPoint a (-b)))
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=ρ)
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*ρ ≤ stop.Q.R) (hρS : stop.Q.U*(2*ρ) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*ρ) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re) (hOutSmall : stop.Q.K*(2*ρ)<μ/stop.Q.V)
    (hCut : stop.Q.C₁*ρ < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (tip : Bool) {w : ℂ} (hIm : w.im≠0) (hSrc : w∉range (physicalMomentPoint a b χ))
    (hIn : ‖w-(stop.E tip).chart.tip‖ < (stop.E tip).ρ)
    (hOther : (stop.E (!tip)).ρ < ‖w-(stop.E (!tip)).chart.tip‖)
    (hBad : if tip then w∉d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ
      else w∉d8InternalAirySectorInterfaces DL stop.Q.C₁ ρ) (ell : ℂ) (j : Fin 2) :
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W →
    0 < d → Integrable (firstModeSourceDensity q p a b d ε χ c) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro HS hd hInt
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hTipK (t : Bool) : (stop.E t).chart.tip∈curvedCut b χ := by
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
    have he : (stop.E tip).ρ < M*ρ := by
      rw [hRadius]
      simpa only [one_mul] using (mul_lt_mul_of_pos_right hM hρ)
    exact (hN.trans_lt hIn).trans he
  have hDom : w ∈ firstModeLogDomain d := HS.tube_subset hTub
  have hRs : ρ ≤ stop.Q.R := by linarith only [hρ,hρR]
  have hSs : 0 < stop.Q.S := stop.Q.t₀_pos.trans (stop.Q.t₀_lt_t₁.trans stop.Q.t₁_lt_S)
  cases tip
  · have hw : w∈ball (cartPoint a (-b)) ρ := by
      simpa only [hTip,hRadius,Bool.false_eq_true,if_false,mem_ball,dist_eq_norm] using hIn
    have hm := actual_chart_disk_model_admitted CL hρ hρR hρS hw
    have hwU : conj w∈ball (cartPoint a b) ρ := by
      have hc : conj (cartPoint a (-b)) = cartPoint a b := by
        apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
      rw [mem_ball,dist_eq_norm,← hc,← map_sub,Complex.norm_conj]
      simpa only [mem_ball,dist_eq_norm] using hw
    have hBadU : conj w∉d8InternalAirySectorInterfaces DU stop.Q.C₁ ρ := by
      exact (actual_internalAiry_sectorInterfaces_conj_iff DU DL
        (by apply Complex.ext <;> simp [cartPoint_re,cartPoint_im])
        (by simpa only [min_self] using hCut) hInv hSs hSs w).not.mp hBad
    have hOffU := actual_original_source_off_conj hEnds hEven hSrc
    have hImU : (conj w).im≠0 := by simpa using hIm
    have hDomU : conj w ∈ firstModeLogDomain d := by
      have hN := infDist_le_dist_of_mem (x:=conj w) (hTipK true)
      have hN' : infDist (conj w) (curvedCut b χ) ≤ ‖conj w-cartPoint a b‖ := by
        simpa [dist_eq_norm,hTip] using hN
      have hn : ‖conj w-cartPoint a b‖ < ρ := by simpa only [mem_ball,dist_eq_norm] using hwU
      have hp : ρ < M*ρ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ
      exact HS.tube_subset (show conj w ∈ physicalCutTube (curvedCut b χ) (M*ρ) from (hN'.trans_lt hn).trans hp)
    obtain ⟨hP,hU⟩ := firstMode_upper_P_analytic_and_unit_off_original_and_internal
      (q:=(q:ℝ)) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) stop.Q DU CU hFU hqR hd hρ hdhiU hCU
      HS hwU (actual_chart_disk_model_admitted CU hρ hρR hρS hwU) hBadU hb hu hRight hOffU hImU hDomU
      hρR hρS hSmall hμ hAxis hOutSmall
    have hG := d8ActualModel_sector_guards_of_offInternalInterfaces DL hρ hdhiL hCL hRs hSs.le
      (ball_subset_closedBall hw) (by simpa only [hFL] using ball_subset_closedBall hm) hBad
    have hG' : stop.F false w∈slitPlane ∧ (stop.F false w).arg≠0 ∧
        (stop.F false w).arg≠2*Real.pi/3 ∧ (stop.F false w).arg≠ -(2*Real.pi/3) := by
      simpa only [hFL] using hG
    exact firstMode_stopped_H_lower_entry_analyticAt_of_reflected_firstMode_P stop HS hd hu c ell hInt hSrc hIm
      ((CL.forward w (ball_subset_closedBall (ball_subset_ball hRs hw))).1.continuousAt)
      hG'.1 hG'.2.2.1 hG'.2.2.2 hIn hOther (Or.inr hDom) j hP hU
  · have hw : w ∈ ball (cartPoint a b) ρ := by
      simpa only [hTip,hRadius,if_true,mem_ball,dist_eq_norm] using hIn
    exact firstMode_stopped_H_upper_analytic_off_internal stop hq DU CU hFU hρ hdhiU hCU
      hd hb hu hM HS (hTip true) (hRadius true) hIn hOther
      (actual_chart_disk_model_admitted CU hρ hρR hρS hw) hBad hRight hSrc hIm
      hρR hρS hSmall hμ hAxis hOutSmall c ell hInt j

end
end Nuttall.DeficitII
