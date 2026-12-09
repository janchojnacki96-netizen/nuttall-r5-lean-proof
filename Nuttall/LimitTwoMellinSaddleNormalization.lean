import Nuttall.LimitTwoMellinSaddleContour

/-! Exact extraction of the growing central factors and their real
height bound at the true upper saddle. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric MeasureTheory
open scoped Topology Interval

private theorem baseUpperSaddle_re : mellinBaseUpperSaddle.re = 0 := by
  simp [mellinBaseUpperSaddle,Complex.mul_re]

private theorem normDisk_margin {z : ℂ} (hz : z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) :
    mellinSaddleHeight/2≤|z.im| ∧ |z.re|≤mellinSaddleHeight/4 := by
  have H : ‖z-mellinBaseUpperSaddle‖≤mellinSaddleHeight/4 := by
    simpa [mem_closedBall,dist_eq_norm] using hz
  have HR : |z.re|≤mellinSaddleHeight/4 := by
    simpa only [Complex.sub_re,baseUpperSaddle_re,sub_zero] using (Complex.abs_re_le_norm _).trans H
  have HI : |z.im-mellinSaddleHeight|≤mellinSaddleHeight/4 := by
    simpa only [Complex.sub_im,mellinBaseUpperSaddle_im] using (Complex.abs_im_le_norm _).trans H
  exact ⟨by linarith only [(abs_le.mp HI).1,le_abs_self z.im,mellinSaddleHeight_pos], HR⟩

private theorem tendsto_mellinBasePhase_center {ι : Type*} {l : Filter ι}
    {x : ι → ℝ} {w : ι → ℂ}
    (hx : Tendsto x l (𝓝 0)) (hw : Tendsto w l (𝓝 mellinBaseUpperSaddle)) :
    Tendsto (fun i => mellinBasePhase (w i) (x i)) l (𝓝 (mellinBasePhase mellinBaseUpperSaddle 0)) := by
  have hZ : mellinBaseUpperSaddle.im≠0 := by rw [mellinBaseUpperSaddle_im]; exact mellinSaddleHeight_pos.ne'
  have H := (analyticAt_mellinBasePhase_of_im hZ 0).continuousAt.tendsto.comp hw
  have HX := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hx
  have HT := H.add ((hw.mul HX).div_const (4:ℂ))
  simp only [Complex.ofReal_zero,mul_zero,zero_div,add_zero] at HT
  convert HT using 1
  funext i
  unfold mellinBasePhase
  simp only [Function.comp_def,Complex.ofReal_zero,add_zero,mul_one]
  ring

/-- Along true physical parameters approaching the base saddle, the
normalized canonical log perturbation vanishes. The estimate uses
the derivative on an actual convex disk, not a branch guessed at
the endpoints. -/
theorem tendsto_mellinPerturbedPhase_center_of_RR {ι : Type*} {l : Filter ι}
    (T : ℝ) {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ}
    (hq : Tendsto q l atTop) (hx : Tendsto x l (𝓝 0))
    (hw : Tendsto w l (𝓝 mellinBaseUpperSaddle))
    (HR : ∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
      t i∈Ioc (0:ℝ) T) :
    Tendsto (fun i => mellinPerturbedPhase (q i) (t i) (x i) (w i)) l
      (𝓝 (mellinBasePhase mellinBaseUpperSaddle 0)) := by
  let c := mellinSaddleHeight/2
  let d := mellinSaddleHeight/4
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hd : 0<d := by unfold d; positivity [mellinSaddleHeight_pos]
  obtain ⟨K,hK,HK⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 0
  let H (i : ι) := (thetaMellinCanonicalLog (q i) (t i) (w i)-
    thetaMellinCanonicalLog (q i) (t i) mellinBaseUpperSaddle)/(criticalWindowRadius (q i):ℂ)
  have Hlim : Tendsto H l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_order.2
    constructor
    · intro z hz
      exact Eventually.of_forall fun i => hz.trans_le (norm_nonneg _)
    · intro z hz
      let ε := z/(2*K*d)
      have hε : 0<ε := by unfold ε; positivity
      filter_upwards [hq.eventually HK,hq.eventually (eventually_thetaJacobiRootMass_le_of_RR T ε hε),
        hq.eventually (eventually_thetaJacobiRootStrip_scaled_of_RR T c hc),
        hq.eventually eventually_criticalFloor_bounds,HR,hw.eventually (closedBall_mem_nhds _ hd)]
        with i HH HM HS HF HI HW
      let a := criticalWindowRadius (q i)
      let L := thetaMellinCanonicalLog (q i) (t i)
      have hA : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius (q i) from
        zero_lt_one.trans_le HF.2.2.1)
      have HStrip := HS (r i) HI.1 HI.2.1 (t i) HI.2.2
      have hLog (v : ℂ) (hv : v∈closedBall mellinBaseUpperSaddle d) : DifferentiableAt ℂ L v :=
        (analyticAt_rootStripLog_of_margin _ hA hc (normDisk_margin hv).1 HStrip).differentiableAt
      have hDer (v : ℂ) (hv : v∈closedBall mellinBaseUpperSaddle d) :
          ‖deriv L v‖≤K*thetaJacobiRootMass (q i) (t i) := by
        simpa only [zero_add,iteratedDeriv_one] using
          (HH (r i) HI.1 HI.2.1 (t i) HI.2.2 v (normDisk_margin hv).1).2
      have HL := Convex.norm_image_sub_le_of_norm_deriv_le hLog hDer
        (convex_closedBall _ _) (mem_closedBall_self hd.le) HW
      have hW : ‖w i-mellinBaseUpperSaddle‖≤d := by simpa [mem_closedBall,dist_eq_norm] using HW
      have HMass := HM (r i) HI.1 HI.2.1 (t i) HI.2.2
      have HB : ‖L (w i)-L mellinBaseUpperSaddle‖≤K*(ε*(a:ℝ))*d := by
        exact HL.trans (mul_le_mul (mul_le_mul_of_nonneg_left HMass hK.le) hW
          (norm_nonneg _) (mul_nonneg hK.le (by positivity)))
      have E : K*(ε*(a:ℝ))*d=z*(a:ℝ)/2 := by unfold ε; field_simp
      rw [E] at HB
      change ‖(L (w i)-L mellinBaseUpperSaddle)/(a:ℂ)‖<z
      rw [norm_div,Complex.norm_natCast]
      exact (div_lt_iff₀ hA).mpr (by linarith only [HB,mul_pos hz hA])
  simpa only [add_zero,mellinPerturbedPhase,H] using (tendsto_mellinBasePhase_center hx hw).add Hlim

noncomputable def mellinSaddleFactor (q : ℕ) (t x : ℝ) (w : ℂ) : ℂ :=
  let a := criticalWindowRadius q
  Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
    frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
    Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x w)

noncomputable def mellinSaddleLocalIntegral (q : ℕ) (t x : ℝ) (w : ℂ) (δ : ℝ) : ℂ :=
  let a := criticalWindowRadius q
  let F := mellinPerturbedPhase q t x
  ∫ y : ℝ in -δ..δ, mellinLocalAmplitude a (w+(y:ℂ)*Complex.I) x*
    Complex.exp ((a:ℂ)*(F (w+(y:ℂ)*Complex.I)-F w))

/-- Exact factorization across the bounded physical upper segment.
It includes the whole complex saddle factor, not just its norm. -/
theorem eventually_mellinSaddleVerticalSegment_eq_factor_mul_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
      ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
        let a := criticalWindowRadius q
        let x := mellinModePhaseCoordinate a Z t
        ∀ δ : ℝ, 0<δ → δ≤mellinSaddleHeight/8 →
        ∀ w∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/8),
        mellinSaddleVerticalSegment
          (fun z => frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)) w δ =
        mellinSaddleFactor q t x w*mellinSaddleLocalIntegral q t x w δ := by
  let c := mellinSaddleHeight/2
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hcw : c≤mellinSaddleHeight := (half_lt_self mellinSaddleHeight_pos).le
  have hA := tendsto_criticalWindowRadius_atTop
  filter_upwards [eventually_frozenMellinIntegrand_eq_perturbed_phase_of_RR T c hc hcw,
    hA.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10/c)))]
    with q HQ HA r hr hRR t ht Z hZ a x δ hδ hd w hw
  have hL : 0<(a:ℝ) := (by positivity : 0<10/c).trans_le HA
  unfold mellinSaddleVerticalSegment mellinSaddleLocalIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by linarith only [hδ] : -δ≤δ)] at hy
  let z := w+(y:ℂ)*Complex.I
  have hz : z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4) := by
    have hW : ‖w-mellinBaseUpperSaddle‖≤mellinSaddleHeight/8 := by simpa [mem_closedBall,dist_eq_norm] using hw
    have hY : ‖z-w‖≤mellinSaddleHeight/8 := by
      simpa [z,norm_mul,Complex.norm_real,Real.norm_eq_abs] using (abs_le.mpr hy).trans hd
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (by linarith only [hW,hY])
  obtain ⟨hzIm,hzRe⟩ := normDisk_margin hz
  have hzNorm : c≤‖z‖ := hzIm.trans (Complex.abs_im_le_norm _)
  let W := (a:ℂ)*(-z/4)
  have HNorm : ‖W‖=(a:ℝ)*‖z‖/4 := by
    unfold W
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg]
    norm_num
    ring
  have HLarge : max 1 (2*(5/4:ℝ))≤‖W‖ := by
    norm_num
    rw [HNorm]
    have J := (div_le_iff₀ hc).mp HA
    have K := mul_le_mul_of_nonneg_left hzNorm hL.le
    linarith only [J,K]
  have HSector : (2*(1/4:ℝ)-1)*‖W‖≤W.re := by
    have J : (2*(1/4:ℝ)-1)*‖z‖≤-z.re := by
      norm_num
      unfold c at hzNorm
      linarith only [hzNorm,(abs_le.mp hzRe).2]
    have HRe : W.re=(a:ℝ)*(-z.re/4) := by
      unfold W
      rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re]
      simp
    rw [HNorm,HRe]
    linarith only [mul_le_mul_of_nonneg_left J hL.le]
  have HE := HQ r hr hRR t ht Z hZ z hzIm (η:=1/4) (by norm_num) (by norm_num) HSector HLarge
  change _ = mellinSaddleFactor q t x w*(mellinLocalAmplitude a z x*
    Complex.exp ((a:ℂ)*(mellinPerturbedPhase q t x z-mellinPerturbedPhase q t x w)))
  have H : frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z) =
      Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
        frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
        Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x z)*mellinLocalAmplitude a z x := HE
  change frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z) = _
  rw [H]
  unfold mellinSaddleFactor
  change _ = (Complex.exp (((a:ℂ)+3/2)*(Real.log (a:ℝ):ℂ)+(t:ℂ))*
    frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*mellinBaseUpperSaddle)*
    Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x w))*
    (mellinLocalAmplitude a z x*Complex.exp ((a:ℂ)*
      (mellinPerturbedPhase q t x z-mellinPerturbedPhase q t x w)))
  have E : Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x w)*
    Complex.exp ((a:ℂ)*(mellinPerturbedPhase q t x z-mellinPerturbedPhase q t x w)) =
    Complex.exp ((a:ℂ)*mellinPerturbedPhase q t x z) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← E]
  ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_mellinPerturbedPhase_center_of_RR
#print axioms Nuttall.LimitTwo.eventually_mellinSaddleVerticalSegment_eq_factor_mul_of_RR
