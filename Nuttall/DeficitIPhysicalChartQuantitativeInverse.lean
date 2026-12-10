import Nuttall.DeficitIEndpointChartUniformInput
import Nuttall.DeficitIQuantitativeInverseChart

/-!
# Quantitative inverse for the actual Airy coordinate

This combines the physical phase estimates with the closed-disk inverse
theorem. The inverse takes values in the physical plane, not in the
coordinate translated to zero. The radius is common to both physical
tips and all admissible saddle parameters. Analyticity and all bounds
hold also on the boundary of the displayed target disk.
-/

noncomputable section

open Set Metric Complex
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped NNReal

namespace Nuttall.DeficitI

/-- Certificate in physical coordinates. The input A is the actual
tip; L is the forward chart in the translated coordinate z-A. -/
structure PhysicalEndpointInverseCertificate (A : ℂ) (L : ℂ → ℂ)
    (r s dlo dhi K : ℝ) where
  Z : ℂ → ℂ
  Z₁ : ℂ → ℂ
  Z₂ : ℂ → ℂ
  zero : Z 0 = A
  centerDerivative : Z₁ 0 = (deriv L 0)⁻¹
  centerSpeedLower : dhi⁻¹ ≤ ‖Z₁ 0‖
  right : ∀ w ∈ closedBall (0:ℂ) s,
    Z w ∈ ball A r ∧ L (Z w-A) = w
  left : ∀ z ∈ closedBall A r, L (z-A) ∈ closedBall (0:ℂ) s → Z (L (z-A)) = z
  analytic : ∀ w ∈ closedBall (0:ℂ) s, AnalyticAt ℂ Z w
  first : ∀ w ∈ closedBall (0:ℂ) s,
    HasDerivAt Z (Z₁ w) w ∧ Z₁ w = (deriv L (Z w-A))⁻¹
  second : ∀ w ∈ closedBall (0:ℂ) s,
    HasDerivAt Z₁ (Z₂ w) w ∧ Z₂ w = -(deriv (deriv L) (Z w-A))/(deriv L (Z w-A))^3
  relativeFirst : ∀ w ∈ closedBall (0:ℂ) s,
    ‖Z₁ w-Z₁ 0‖ ≤ ‖Z₁ 0‖/8
  secondBound : ∀ w ∈ closedBall (0:ℂ) s,
    ‖Z₂ w‖ ≤ K/((8/9)*dlo)^3
  distortion : ∀ u ∈ closedBall (0:ℂ) s, ∀ w ∈ closedBall (0:ℂ) s,
    ‖w-u‖/((10/9)*dhi) ≤ ‖Z w-Z u‖ ∧ ‖Z w-Z u‖ ≤ ‖w-u‖/((8/9)*dlo)

private theorem physical_chart_mem_translate {A z : ℂ} {r : ℝ}
    (hz : z ∈ closedBall A r) : z-A ∈ closedBall (0:ℂ) r := by
  simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hz

/-- Quantitative assembly of a forward chart centered in translated
coordinates. The declared common image half-disk is allowed to be
smaller than the half-disk of each individual chart. -/
theorem physicalEndpointInverse_of_forward
    {L : ℂ → ℂ} {A : ℂ} {r dlo dhi K : ℝ}
    (hr : 0 < r) (hdlo : 0 < dlo)
    (hL0 : L 0 = 0)
    (hlo : dlo ≤ ‖deriv L 0‖) (hhi : ‖deriv L 0‖ ≤ dhi)
    (hF : ∀ x ∈ closedBall (0:ℂ) r, AnalyticAt ℂ L x ∧
      ‖deriv (deriv L) x‖ ≤ K ∧ ‖deriv L x-deriv L 0‖ ≤ (1/9)*‖deriv L 0‖) :
    Nonempty (PhysicalEndpointInverseCertificate A L r ((7/8)*dlo*r/2) dlo dhi K) := by
  let F (z : ℂ) := L (z-A)
  let F₁ (z : ℂ) := deriv L (z-A)
  let F₂ (z : ℂ) := deriv (deriv L) (z-A)
  let s := (7/8)*dlo*r/2
  have ha : 0 < ‖deriv L 0‖ := hdlo.trans_le hlo
  have hhi' : 0 < dhi := ha.trans_le hhi
  have hF0 : F A = 0 := by simpa [F] using hL0
  have hFa (z : ℂ) (hz : z ∈ closedBall A r) : AnalyticAt ℂ F z := by
    have H : AnalyticAt ℂ (fun z : ℂ => z-A) z := analyticAt_id.sub analyticAt_const
    exact (hF _ (physical_chart_mem_translate hz)).1.comp (f := fun z : ℂ => z-A) H
  have hF₁ (z : ℂ) (hz : z ∈ closedBall A r) : HasDerivAt F (F₁ z) z := by
    have H := ((hF _ (physical_chart_mem_translate hz)).1.differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id' z).sub_const A)
    simpa [F₁,F,Function.comp_def] using H
  have hF₂ (z : ℂ) (hz : z ∈ closedBall A r) : HasDerivAt F₁ (F₂ z) z := by
    have H := ((hF _ (physical_chart_mem_translate hz)).1.deriv.differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id' z).sub_const A)
    simpa [F₁,F₂,Function.comp_def] using H
  let D : QuantitativeInverseChartData := {
    F := F
    F₁ := F₁
    center := A
    A := deriv L 0
    R := r
    η := ⟨1/9, by norm_num⟩
    R_pos := hr
    η_small := by change (1/9:ℝ) ≤ 1/8; norm_num
    A_ne := norm_pos_iff.mp ha
    zero := hF0
    atCenter := by simp [F₁]
    analytic := hFa
    deriv := hF₁
    close := fun z hz => (hF _ (physical_chart_mem_translate hz)).2.2
  }
  have hm : 0 < (8/9)*dlo := by positivity
  have hM : 0 < (10/9)*dhi := by positivity
  have hm' : (8/9)*dlo ≤ D.m := by
    change (8/9)*dlo ≤ (1-1/9)*‖deriv L 0‖
    rw [show (1-1/9:ℝ) = 8/9 by norm_num]
    exact mul_le_mul_of_nonneg_left hlo (by norm_num)
  have hM' : D.M ≤ (10/9)*dhi := by
    change (1+1/9)*‖deriv L 0‖ ≤ (10/9)*dhi
    rw [show (1+1/9:ℝ) = 10/9 by norm_num]
    exact mul_le_mul_of_nonneg_left hhi (by norm_num)
  have hs : s ≤ D.imageRadius/2 := div_le_div_of_nonneg_right
    (D.imageRadius_uniform_lower hr.le hdlo.le le_rfl hlo) (by norm_num)
  have hi {w : ℂ} (hw : w ∈ closedBall (0:ℂ) s) :
      w ∈ ball (0:ℂ) D.imageRadius :=
    closedBall_subset_ball (lt_of_le_of_lt hs (by linarith [D.imageRadius_pos])) hw
  have hB (z : ℂ) (hz : z ∈ closedBall D.center D.R) : ‖F₂ z‖ ≤ K :=
    (hF _ (physical_chart_mem_translate hz)).2.1
  have hB₀ : 0 ≤ K := (norm_nonneg _).trans (hB D.center (mem_closedBall_self D.R_pos.le))
  have hη : (D.η : ℝ) ≤ 1/9 := le_rfl
  have hdata (w : ℂ) (hw : w ∈ closedBall (0:ℂ) s) :=
    D.inverse_closed_halfDisk hη w (closedBall_subset_closedBall hs hw)
  refine ⟨{
    Z := D.inverse
    Z₁ := D.inverseDerivative
    Z₂ := fun w => -(F₂ (D.inverse w))/(F₁ (D.inverse w))^3
    zero := D.inverse_zero
    centerDerivative := D.inverseDerivative_zero
    centerSpeedLower := ?_
    right := fun w hw => ⟨(hdata w hw).1,(hdata w hw).2.1⟩
    left := fun z hz hw => D.inverse_left hz (ball_subset_closedBall (hi hw))
    analytic := fun w hw => (hdata w hw).2.2.1
    first := fun w hw => ⟨(hdata w hw).2.2.2.1, rfl⟩
    second := fun w hw => ⟨D.inverseDerivative_hasDerivAt hF₂ (hi hw), rfl⟩
    relativeFirst := ?_
    secondBound := ?_
    distortion := ?_
  }⟩
  · rw [D.inverseDerivative_zero]
    change dhi⁻¹ ≤ ‖(deriv L 0)⁻¹‖
    rw [norm_inv]
    exact inv_anti₀ ha hhi
  · intro w hw
    rw [D.inverseDerivative_zero]
    exact (hdata w hw).2.2.2.2
  · intro w hw
    apply (D.inverse_second_deriv_bound hB (hi hw)).trans
    exact div_le_div_of_nonneg_left hB₀ (by positivity) (pow_le_pow_left₀ hm.le hm' 3)
  · intro u hu w hw
    obtain ⟨hleft,hright⟩ := D.inverse_distortion
      (ball_subset_closedBall (hi hu)) (ball_subset_closedBall (hi hw))
    exact ⟨(div_le_div_of_nonneg_left (norm_nonneg _) D.M_pos hM').trans hleft,
      hright.trans (div_le_div_of_nonneg_left (norm_nonneg _) hm hm')⟩

/-- Explicit upper direct slope, hence reciprocal lower speed of Z.
All three constants are independent of rank and of the choice of tip. -/
def endpointChartUpper (C E : ℝ) : ℝ :=
  let d := min (endpointUMin C) (endpointBMin C E) / 2
  let KM := (2/endpointRMin C+E)/(d/2)
  max 1 ((1+2*endpointRMax C)*KM/2)

theorem endpointChartUpper_pos (C E : ℝ) : 0 < endpointChartUpper C E :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _ : (1:ℝ) ≤ _)

/-- The upper bound is for the same branch as B's L, not for a
coordinate changed by a hidden rotation. -/
theorem endpointPhysicalChart_deriv_upper
    {C E a b u h R ε σ : ℝ}
    (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R) (he : 0 ≤ ε) (heE : ε ≤ E)
    (hσ : σ = 1 ∨ σ = -1)
    (hRlo : endpointRMin C ≤ R) (huLo : endpointUMin C ≤ u)
    (hbLo : endpointBMin C E ≤ b) (hbHi : b ≤ endpointRMax C) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
    ‖deriv (chartL H κ) 0‖ ≤ endpointChartUpper C E := by
  intro A B₀ H κ
  let d := min (endpointUMin C) (endpointBMin C E) / 2
  let KM := (2/endpointRMin C+E)/(d/2)
  have hloU : 0 < endpointUMin C := endpointUMin_pos C
  have hloB : 0 < endpointBMin C E := endpointBMin_pos hE
  have hloR : 0 < endpointRMin C := endpointRMin_pos C
  have hb : 0 < b := hloB.trans_le hbLo
  have hd : 0 < d := div_pos (lt_min hloU hloB) (by norm_num)
  have hdl : 2*d ≤ u := by
    dsimp [d]
    linarith [(min_le_left (endpointUMin C) (endpointBMin C E)).trans huLo]
  have hdb : 2*d ≤ |A.im| := by
    have H' : |A.im| = b := by
      rcases hσ with hs | hs <;> simp [A,endpointPoint,hs,abs_of_nonneg hb.le]
    rw [H']
    dsimp [d]
    linarith [(min_le_right (endpointUMin C) (endpointBMin C E)).trans hbLo]
  obtain ⟨hMa, hMb⟩ := endpointPhaseMultiplier_uniformDisk hu hh hR he hd
    (show 0 ≤ A.re from ha) hdl hdb
  have h0 : (0:ℂ) ∈ ball 0 (d/2) := mem_ball_self (by positivity)
  have hM : ‖phaseM u h R ε A‖ ≤ KM := by
    have Hv := hMb 0 h0
    rw [add_zero] at Hv
    exact Hv.trans (div_le_div_of_nonneg_right
      (add_le_add (div_le_div_of_nonneg_left (by norm_num) hloR hRlo) heE) (by positivity))
  have hH : AnalyticAt ℂ H 0 := endpointH_analytic (hMa 0 h0)
  have hHval : H 0 = B₀ * phaseM u h R ε A := by simp [H,endpointH,rootFactor_zero]
  have hHpos : 0 < (H 0).re := by
    rw [hHval]
    exact endpoint_B0_phaseM_re_pos ha hb hu hh hR he hσ
  obtain ⟨_,_,hdL,_⟩ := endpoint_chart_local κ hH hHpos
  have hBn : ‖B₀‖^2 = 2*b := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases hσ with hs | hs <;>
      simp [B₀,endpointFactor,hs,← pow_two,Real.sq_sqrt hb.le] <;> ring
  have hBn' : ‖B₀‖ ≤ 1+2*endpointRMax C := by
    nlinarith only [hBn, hbHi, sq_nonneg (‖B₀‖-1)]
  have hHb : ‖H 0‖ ≤ (1+2*endpointRMax C)*KM := by
    rw [hHval, norm_mul]
    exact mul_le_mul hBn' hM (norm_nonneg _)
      (by have := endpointRMax_pos C; positivity)
  have hQnorm : ‖chartQ H 0‖ ≤ (1+2*endpointRMax C)*KM/2 := by
    rw [chartQ_zero, norm_div, show ‖(2:ℂ)‖ = 2 by simp]
    exact div_le_div_of_nonneg_right hHb (by norm_num)
  have hQne : chartQ H 0 ≠ 0 := by
    intro heq
    have hHr : (chartQ H 0).re = (H 0).re/2 := by
      rw [chartQ_zero, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    rw [heq,Complex.zero_re] at hHr
    linarith
  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with hs | hs <;>
      simp [κ,hs,Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  have hcub : (chartScale H κ 0)^3 = -(chartQ H 0) := by
    unfold chartScale
    rw [← Complex.exp_nat_mul _ 3,
      show ((3:ℕ):ℂ)*((Complex.log (chartQ H 0)-κ)/3) =
        Complex.log (chartQ H 0)+(-κ) by ring, Complex.exp_add, Complex.exp_log hQne, hκ]
    ring
  let x := ‖chartScale H κ 0‖
  have hxcube : x^3 = ‖chartQ H 0‖ := by dsimp [x]; rw [← norm_pow,hcub,norm_neg]
  rw [hdL.deriv,norm_pow]
  change x^2 ≤ max 1 ((1+2*endpointRMax C)*KM/2)
  by_cases hx : x ≤ 1
  · have H' : x^2 ≤ 1 := by
      calc
        x^2 ≤ (1:ℝ)^2 := (sq_le_sq₀ (norm_nonneg (chartScale H κ 0)) (by norm_num)).mpr hx
        _ = 1 := by norm_num
    exact H'.trans (le_max_left _ _)
  · have hnx : x^2 ≤ x^3 := by
      nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (sq_nonneg x)]
    exact hnx.trans ((hxcube.le.trans hQnorm).trans (le_max_right _ _))

/-- Uniform physical inverse for both actual tips with the exact saddle
equations of §5. No unrelated scaling or separately chosen inverse
germ occurs in the resulting certificate.  In particular this gives
the 1/8 inverse tolerance used in the D8 circle and Airy-ray estimates. -/
theorem physicalEndpointInverse_uniform {C E : ℝ} (hE : 0 ≤ E) :
    ∃ r > 0, ∃ s > 0, ∃ dlo > 0, ∃ dhi > 0, ∃ K > 0,
    ∀ {a b u h R lam ε σ : ℝ},
      0 ≤ a → 0 ≤ b → 0 < u → 0 < R →
      0 ≤ ε → ε ≤ E → (1/2:ℝ) ≤ lam → lam ≤ 4/3 →
      (σ = 1 ∨ σ = -1) →
      h = lam * R / (2 + ε * R) →
      u = R - h → a = u - h → b^2 = 4*u*h →
      2/R = 1 + ε*(Real.log u + 1-C) →
      let A := endpointPoint a b σ
      let B₀ := endpointFactor b σ
      let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
      let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
      let L := chartL H κ
      Nonempty (PhysicalEndpointInverseCertificate A L r s dlo dhi K) := by
  obtain ⟨r, hr, dlo, hdlo, K, hK, hF⟩ := endpointPhysicalChart_uniformInput (C := C) hE
  let dhi := endpointChartUpper C E
  let s := (7/8)*dlo*r/2
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨r,hr,s,hs,dlo,hdlo,dhi,endpointChartUpper_pos C E,K,hK,?_⟩
  intro a b u h R lam ε σ ha hb hu hR he heE hlam hlM hσ hH hsum hab hb₂ hg A B₀ H κ L
  obtain ⟨hRlo,_,huLo,_,hhLo,_,hbLo,hbHi⟩ := endpointSaddle_box hR hu hb he heE hlam hlM hH hsum hb₂ hg
  have hh : 0 ≤ h := (endpointHMin_pos hE).le.trans hhLo
  have hcenter : ‖deriv L 0‖ ≤ dhi :=
    endpointPhysicalChart_deriv_upper hE ha hu hh hR he heE hσ hRlo huLo hbLo hbHi
  obtain ⟨hL0,hlo,hdisk⟩ := hF ha hb hu hR he heE hlam hlM hσ hH hsum hab hb₂ hg
  exact physicalEndpointInverse_of_forward (A := A) hr hdlo hL0 hlo hcenter
    (fun z hz => ⟨(hdisk z hz).1,(hdisk z hz).2.2⟩)

end Nuttall.DeficitI
