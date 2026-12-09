import Nuttall.LimitTwoMellinLocalTaylor
import Nuttall.LimitTwoMellinAmplitudeLimit
import Nuttall.LimitTwoGaussianSaddle
import Nuttall.LimitTwoMellinAxialTail

/-! The actual upper vertical saddle integral, normalized locally.
The remote parts of the contour are not included here. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric MeasureTheory
open scoped Topology Interval

/-- Locally clip a continuous function to obtain a globally measurable
integrand without creating claims about the contour outside the disk. -/
private theorem measurable_indicator_of_continuousOn_Icc {f : ℝ → ℂ} {d : ℝ}
    (H : ContinuousOn f (Icc (-d) d)) :
    Measurable ((Icc (-d) d).indicator f) := by
  classical
  convert H.measurable_piecewise (g:=Function.const ℝ (0:ℂ)) continuousOn_const measurableSet_Icc using 1
  funext y
  by_cases hy : y∈Icc (-d) d
  · simp [hy]
  · simp [hy]


/-- The Hessian convergence needed in the local theorem follows
directly from the actual root-mass estimate, with no new assumption
about Gamma or the finite degree of the physical operator. -/
theorem tendsto_actual_upper_phase_hessian {ι : Type*} {l : Filter ι}
    (T : ℝ) {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ}
    (hq : Tendsto q l atTop) (hw : Tendsto w l (𝓝 mellinBaseUpperSaddle))
    (HRR : ∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
        t i∈Ioc (0:ℝ) T) :
    Tendsto (fun i => iteratedDeriv 2 (mellinPerturbedPhase (q i) (t i) (x i)) (w i)/2)
      l (𝓝 (mellinBasePhaseZZ mellinBaseUpperSaddle/2)) := by
  let c := mellinSaddleHeight/2
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have HW : ∀ᶠ i in l, c≤|(w i).im| := by
    have hLim : Tendsto (fun i => |(w i).im|) l (𝓝 |mellinBaseUpperSaddle.im|) :=
      (continuous_abs.comp continuous_im).continuousAt.tendsto.comp hw
    have hN : Ici c ∈ 𝓝 |mellinBaseUpperSaddle.im| := by
      rw [mellinBaseUpperSaddle_im,abs_of_pos mellinSaddleHeight_pos]
      exact Ici_mem_nhds (half_lt_self mellinSaddleHeight_pos)
    exact hLim.eventually hN
  obtain ⟨C,hC,HC⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  let G (i : ι) : ℂ := iteratedDeriv 2 (thetaMellinCanonicalLog (q i) (t i)) (w i) /
    (criticalWindowRadius (q i):ℂ)
  have Hsmall : Tendsto G l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun _ => hb.trans_le (norm_nonneg _)
    · intro b hb
      have he : 0 < b/(2*C) := div_pos hb (by positivity)
      filter_upwards [hq.eventually HC,hq.eventually (eventually_thetaJacobiRootMass_le_of_RR T (b/(2*C)) he),
        hq.eventually eventually_criticalFloor_bounds,HRR,HW] with i Hi HM HF HR HH
      let a := criticalWindowRadius (q i)
      have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le HF.2.2.1)
      have Hc := (Hi (r i) HR.1 HR.2.1 (t i) HR.2.2 (w i) HH).2
      have Hmass := HM (r i) HR.1 HR.2.1 (t i) HR.2.2
      change ‖iteratedDeriv 2 (thetaMellinCanonicalLog (q i) (t i)) (w i)/(a:ℂ)‖<b
      rw [norm_div,Complex.norm_natCast]
      apply (div_lt_iff₀ ha).mpr
      have HE := mul_le_mul_of_nonneg_left Hmass hC.le
      have E : C*(b/(2*C)*(a:ℝ))=b*(a:ℝ)/2 := by field_simp
      rw [E] at HE
      linarith only [Hc,HE,mul_pos hb ha]
  have hZ₀ : mellinBaseUpperSaddle ≠ 0 := by
    intro h
    have H := mellinBaseUpperSaddle_im
    simp [h] at H
    exact mellinSaddleHeight_pos.ne' H.symm
  have HH := ((mellinBasePhaseZZ_hasDerivAt hZ₀).continuousAt.tendsto.comp hw).add Hsmall
  have HD := HH.div_const (2:ℂ)
  rw [add_zero] at HD
  apply HD.congr'
  filter_upwards [hq.eventually (eventually_thetaJacobiRootStrip_scaled_of_RR T c hc),
    hq.eventually eventually_criticalFloor_bounds,HRR,HW] with i HS HF HR HDisk
  let a := criticalWindowRadius (q i)
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le HF.2.2.1)
  have HS' := HS (r i) HR.1 HR.2.1 (t i) HR.2.2
  have H := iteratedDeriv_mellinPerturbedPhase (x:=x i) hc ha HDisk HS' (by norm_num : (0:ℕ)<2)
  rw [iteratedDeriv_mellinBasePhase_two (abs_pos.mp (hc.trans_le HDisk))] at H
  change (mellinBasePhaseZZ (w i)+G i)/2 =
    iteratedDeriv 2 (mellinPerturbedPhase (q i) (t i) (x i)) (w i)/2
  rw [H]

/-- Gaussian limit along any sequence of actual stationary points
tending to the upper base saddle. Expanding factors are normalized
out before integration. The assumptions name exactly the physical
RR, critical scale, and limiting Hessian. -/
private theorem tendsto_actual_upper_local_gaussian_small_radius {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ℝ) :
    ∃ δ > (0:ℝ), δ≤mellinSaddleHeight/8 ∧ ∀ {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ},
      Tendsto q l atTop → Tendsto (fun i => criticalWindowRadius (q i)) l atTop →
      Tendsto x l (𝓝 0) → Tendsto w l (𝓝 mellinBaseUpperSaddle) →
      (∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
        t i∈Ioc (0:ℝ) T ∧ mellinPerturbedPhaseZ (q i) (t i) (x i) (w i)=0) →
      Tendsto (fun i => iteratedDeriv 2 (mellinPerturbedPhase (q i) (t i) (x i)) (w i)/2)
        l (𝓝 (mellinBasePhaseZZ mellinBaseUpperSaddle/2)) →
      Tendsto (fun i =>
        let a := criticalWindowRadius (q i)
        let F := mellinPerturbedPhase (q i) (t i) (x i)
        (Real.sqrt (a:ℝ)) • (∫ y : ℝ in -δ..δ,
          mellinLocalAmplitude a (w i+(y:ℂ)*Complex.I) (x i)*
            Complex.exp ((a:ℂ)*(F (w i+(y:ℂ)*Complex.I)-F (w i))))) l
        (𝓝 (mellinAmplitudeCenter*
          ((Real.pi:ℂ)/(mellinBasePhaseZZ mellinBaseUpperSaddle/2))^(1/2:ℂ))) := by
  obtain ⟨R,δ₀,κ,M,hR,hδ₀,hκ,hM,HT⟩ := eventually_mellinLocalTaylor_of_RR T
  obtain ⟨B,hB,HB⟩ := mellinLocalAmplitude_norm_le_eventually 1
  let c := mellinSaddleHeight/2
  let δ := min δ₀ (mellinSaddleHeight/8)
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hRdisk : 0<mellinSaddleHeight/8 := by positivity [mellinSaddleHeight_pos]
  have hδ : 0<δ := lt_min hδ₀ hRdisk
  refine ⟨δ,hδ,min_le_right ..,?_⟩
  intro q r t x w hq ha hx hw hRR hess
  let a : ι → ℕ := fun i => criticalWindowRadius (q i)
  let D : ℂ := mellinBasePhaseZZ mellinBaseUpperSaddle/2
  have hD : 0<D.re := by
    unfold D
    rw [mellinBasePhaseZZ_at_upperSaddle,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]
    have H : (((Real.pi:ℂ)^2/64+(Real.pi:ℂ)*Complex.I/32)).re = Real.pi^2/64 := by
      simp [Complex.add_re,Complex.mul_re,pow_two]
    rw [H]
    positivity [Real.pi_pos]
  let F (i : ι) := mellinPerturbedPhase (q i) (t i) (x i)
  let Z (i : ι) (y : ℝ) := w i+(y:ℂ)*Complex.I
  let E (i : ι) (y : ℝ) := F i (Z i y)-F i (w i)
  let A (i : ι) (y : ℝ) := mellinLocalAmplitude (a i) (Z i y) (x i)
  let I := Icc (-δ) δ
  let φ (i : ι) := I.indicator (E i)
  let amp (i : ι) := I.indicator (A i)
  let d (i : ι) := iteratedDeriv 2 (F i) (w i)/2
  let err (i : ι) (y : ℝ) := φ i y+d i*(y:ℂ)^2
  let K := max M B
  have hK : 0≤K := hM.le.trans (le_max_left ..)
  have hA : Tendsto (fun i => (a i:ℝ)) l atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hA₀ : ∀ᶠ i in l, 0<a i := ha.eventually (eventually_gt_atTop 0)
  have hW₁ := hw.eventually (closedBall_mem_nhds mellinBaseUpperSaddle hR)
  have hW₂ := hw.eventually (closedBall_mem_nhds mellinBaseUpperSaddle hRdisk)
  have hX := hx.eventually (closedBall_mem_nhds (0:ℝ) zero_lt_one)
  have Hgeo (i : ι) (hi : w i∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/8))
      (y : ℝ) (hy : |y|≤δ) :
      Z i y∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4) ∧ c≤|(Z i y).im| := by
    have hDist : ‖w i-mellinBaseUpperSaddle‖≤mellinSaddleHeight/8 := by
      rw [← dist_eq_norm]
      exact hi
    have hY : ‖Z i y-w i‖≤mellinSaddleHeight/8 := by
      simpa [Z,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hy.trans (min_le_right ..)
    have hDist' : ‖Z i y-mellinBaseUpperSaddle‖≤mellinSaddleHeight/4 :=
      (norm_sub_le_norm_sub_add_norm_sub _ (w i) _).trans (by linarith only [hY,hDist])
    have hIm : mellinSaddleHeight-(Z i y).im≤mellinSaddleHeight/4 := by
      conv_lhs => rw [← mellinBaseUpperSaddle_im,← Complex.sub_im]
      exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        (by rw [norm_sub_rev]; exact hDist'))
    exact ⟨by rw [mem_closedBall,dist_eq_norm]; exact hDist',
      by unfold c; linarith only [hIm,mellinSaddleHeight_pos,le_abs_self (Z i y).im]⟩
  have HM : ∀ᶠ i in l, Measurable (φ i) ∧ Measurable (amp i) := by
    filter_upwards [ha.eventually mellinLocalAmplitude_continuousOn_eventually,hA₀,hW₂,hRR,
      hq.eventually (eventually_thetaJacobiRootStrip_scaled_of_RR T c hc)] with i HA ha₀ HW HR HS
    have haR : 0<(a i:ℝ) := by exact_mod_cast ha₀
    have HZC : Continuous (Z i) := by unfold Z; fun_prop
    have HS' := HS (r i) HR.1 HR.2.1 (t i) HR.2.2.1
    refine ⟨measurable_indicator_of_continuousOn_Icc ?_,measurable_indicator_of_continuousOn_Icc ?_⟩
    · intro y hy
      have H := analyticAt_mellinPerturbedPhase_of_margin (x:=x i) hc haR (Hgeo i HW y (abs_le.mpr hy)).2 HS'
      exact ((ContinuousAt.comp (f:=Z i) H.continuousAt HZC.continuousAt).sub continuousAt_const).continuousWithinAt
    · exact (HA (x i)).comp HZC.continuousOn (fun y hy => (Hgeo i HW y (abs_le.mpr hy)).1)
  have HE : ∀ᶠ i in l, ∀ y : ℝ, |y|≤δ →
      φ i y=-(d i)*(y:ℂ)^2+err i y ∧ ‖err i y‖≤K*|y|^3 ∧
      (φ i y).re≤-(κ/2)*y^2 ∧ ‖amp i y‖≤K := by
    filter_upwards [hq.eventually HT,hW₁,hW₂,hRR,ha.eventually HB,hX] with i H HW HW' HR HH HX y hy
    have hxy : |x i|≤1 := by simpa [mem_closedBall,dist_eq_norm,Real.norm_eq_abs] using HX
    have hYi : y∈I := abs_le.mp hy
    have HT' := (H (r i) HR.1 HR.2.1 (t i) HR.2.2.1 (x i) (w i) HW HR.2.2.2).2 y
      (hy.trans (min_le_left ..))
    change ‖E i y+d i*(y:ℂ)^2‖≤M*|y|^3 ∧ (E i y).re≤-(κ/2)*y^2 at HT'
    have Hφ : φ i y=E i y := indicator_of_mem hYi _
    have HA : amp i y=A i y := indicator_of_mem hYi _
    rw [Hφ,HA]
    refine ⟨by unfold err; rw [Hφ]; ring,?_,HT'.2,?_⟩
    · unfold err
      rw [Hφ]
      exact HT'.1.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (HH (Z i y) (Hgeo i HW' y hy).1 (x i) hxy).trans (le_max_right ..)
  have HApt (u : ℝ) : Tendsto (fun i => amp i (u/Real.sqrt (a i:ℝ))) l (𝓝 mellinAmplitudeCenter) := by
    have hAS := Real.tendsto_sqrt_atTop.comp hA
    have hIS : Tendsto (fun i => (Real.sqrt (a i:ℝ))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hAS
    have hY : Tendsto (fun i => u/Real.sqrt (a i:ℝ)) l (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hIS.const_mul u
    have HZ : Tendsto (fun i => Z i (u/Real.sqrt (a i:ℝ))) l (𝓝 mellinBaseUpperSaddle) := by
      simpa only [Z,Function.comp_def,Complex.ofReal_zero,zero_mul,add_zero] using
        hw.add (((Complex.continuous_ofReal.tendsto _).comp hY).mul_const Complex.I)
    apply (tendsto_mellinLocalAmplitude_center ha HZ hx).congr'
    have Hinc : ∀ᶠ i in l, u/Real.sqrt (a i:ℝ)∈I :=
      hY.eventually (show I∈𝓝 (0:ℝ) from Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ)
    filter_upwards [Hinc] with i hi
    exact (indicator_of_mem hi (A i)).symm
  have HGaussian := tendsto_scaledLocalSaddle_integral_of_pointwise_amp
    hA hδ (half_pos hκ) hK hD hess HApt HM HE
  apply HGaussian.congr'
  filter_upwards [hA₀] with i hi
  rw [integral_scaledLocalSaddle_eq (by exact_mod_cast hi) hδ.le]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by linarith only [hδ] : -δ≤δ)] at hy
  change (I.indicator (A i)) y*Complex.exp ((a i:ℂ)*(I.indicator (E i)) y) =
    A i y*Complex.exp ((a i:ℂ)*E i y)
  rw [indicator_of_mem hy,indicator_of_mem hy]

/-- The local limit with the physical Hessian identified independently. -/
theorem tendsto_actual_upper_local_gaussian {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ℝ) :
    ∃ δ > (0:ℝ), ∀ {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ},
      Tendsto q l atTop → Tendsto (fun i => criticalWindowRadius (q i)) l atTop →
      Tendsto x l (𝓝 0) → Tendsto w l (𝓝 mellinBaseUpperSaddle) →
      (∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
        t i∈Ioc (0:ℝ) T ∧ mellinPerturbedPhaseZ (q i) (t i) (x i) (w i)=0) →
      Tendsto (fun i => iteratedDeriv 2 (mellinPerturbedPhase (q i) (t i) (x i)) (w i)/2)
        l (𝓝 (mellinBasePhaseZZ mellinBaseUpperSaddle/2)) →
      Tendsto (fun i =>
        let a := criticalWindowRadius (q i)
        let F := mellinPerturbedPhase (q i) (t i) (x i)
        (Real.sqrt (a:ℝ)) • (∫ y : ℝ in -δ..δ,
          mellinLocalAmplitude a (w i+(y:ℂ)*Complex.I) (x i)*
            Complex.exp ((a:ℂ)*(F (w i+(y:ℂ)*Complex.I)-F (w i))))) l
        (𝓝 (mellinAmplitudeCenter*
          ((Real.pi:ℂ)/(mellinBasePhaseZZ mellinBaseUpperSaddle/2))^(1/2:ℂ))) := by
  obtain ⟨δ,hδ,_,H⟩ := tendsto_actual_upper_local_gaussian_small_radius (l:=l) T
  exact ⟨δ,hδ,H⟩

/-- The actual local Gaussian under physical RR, with the scale and
limiting Hessian discharged by the independent checked estimates. -/
theorem tendsto_actual_upper_local_gaussian_of_RR_small_radius {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ℝ) :
    ∃ δ > (0:ℝ), δ≤mellinSaddleHeight/8 ∧ ∀ {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ},
      Tendsto q l atTop →
      Tendsto x l (𝓝 0) → Tendsto w l (𝓝 mellinBaseUpperSaddle) →
      (∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
        t i∈Ioc (0:ℝ) T ∧ mellinPerturbedPhaseZ (q i) (t i) (x i) (w i)=0) →
      Tendsto (fun i =>
        let a := criticalWindowRadius (q i)
        let F := mellinPerturbedPhase (q i) (t i) (x i)
        (Real.sqrt (a:ℝ)) • (∫ y : ℝ in -δ..δ,
          mellinLocalAmplitude a (w i+(y:ℂ)*Complex.I) (x i)*
            Complex.exp ((a:ℂ)*(F (w i+(y:ℂ)*Complex.I)-F (w i))))) l
        (𝓝 (mellinAmplitudeCenter*
          ((Real.pi:ℂ)/(mellinBasePhaseZZ mellinBaseUpperSaddle/2))^(1/2:ℂ))) := by
  obtain ⟨δ,hδ,hδ',H⟩ := tendsto_actual_upper_local_gaussian_small_radius (l:=l) T
  refine ⟨δ,hδ,hδ',?_⟩
  intro q r t x w hq hx hw hRR
  exact H hq (tendsto_criticalWindowRadius_atTop.comp hq) hx hw hRR
    (tendsto_actual_upper_phase_hessian (x:=x) T hq hw
      (hRR.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)))

/-- The local limit with both scale and Hessian supplied by the physical estimates. -/
theorem tendsto_actual_upper_local_gaussian_of_RR {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (T : ℝ) :
    ∃ δ > (0:ℝ), ∀ {q r : ι → ℕ} {t x : ι → ℝ} {w : ι → ℂ},
      Tendsto q l atTop →
      Tendsto x l (𝓝 0) → Tendsto w l (𝓝 mellinBaseUpperSaddle) →
      (∀ᶠ i in l, q i+1<r i ∧ reverseSignRegular (psi (2*q i)) (r i) ∧
        t i∈Ioc (0:ℝ) T ∧ mellinPerturbedPhaseZ (q i) (t i) (x i) (w i)=0) →
      Tendsto (fun i =>
        let a := criticalWindowRadius (q i)
        let F := mellinPerturbedPhase (q i) (t i) (x i)
        (Real.sqrt (a:ℝ)) • (∫ y : ℝ in -δ..δ,
          mellinLocalAmplitude a (w i+(y:ℂ)*Complex.I) (x i)*
            Complex.exp ((a:ℂ)*(F (w i+(y:ℂ)*Complex.I)-F (w i))))) l
        (𝓝 (mellinAmplitudeCenter*
          ((Real.pi:ℂ)/(mellinBasePhaseZZ mellinBaseUpperSaddle/2))^(1/2:ℂ))) := by
  obtain ⟨δ,hδ,_,H⟩ := tendsto_actual_upper_local_gaussian_of_RR_small_radius (l:=l) T
  exact ⟨δ,hδ,H⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_actual_upper_local_gaussian

#print axioms Nuttall.LimitTwo.tendsto_actual_upper_local_gaussian_of_RR

#print axioms Nuttall.LimitTwo.tendsto_actual_upper_local_gaussian_of_RR_small_radius
