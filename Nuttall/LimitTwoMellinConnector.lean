import Nuttall.LimitTwoMellinDetourBound
import Nuttall.LimitTwoMellinPhaseDeriv

/-! Exponential suppression under a genuine base-phase gap, with no
restriction to a particular side of the imaginary axis. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology Interval

theorem eventually_frozenMellin_compact_phase_gap_of_RR (T X : ℝ)
    {b B η γ : ℝ} (hb : 0<b) (hB : 0≤B) (hη : 0<η) (hη₁ : η≤1) (hγ : 0<γ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          let x := mellinModePhaseCoordinate a Z t
          |x|≤X → ∀ z : ℂ, b≤‖z‖ → ‖z‖≤B →
          (2*η-1)*‖z‖≤-z.re →
          (mellinBasePhase z x).re≤(mellinBasePhase mellinBaseUpperSaddle 0).re-γ →
          ‖frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)‖ ≤
            C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
              (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-γ/2)) := by
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  obtain ⟨C,hC,HC⟩ := mellinLocalAmplitude_poly_bound_of_sector hb hη hη₁ X
  let C' := C*(1+B)^2
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨C',hC',?_⟩
  have hA := tendsto_criticalWindowRadius_atTop
  filter_upwards [hA.eventually HC,
    hA.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10/b))),
    eventually_frozenThetaInverseSymbol_exp_small_of_RR T b (γ/2) hb (half_pos hγ),
    eventually_criticalFloor_bounds]
      with q HA HL HS HF r hr hRR t ht Z hZ a x hx z hz hZ₂ hZR HGap
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let w := (a:ℂ)*(-z/4)
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hz₀ : z≠0 := norm_pos_iff.mp (hb.trans_le hz)
  have hw : ‖w‖=(a:ℝ)*‖z‖/4 := by
    unfold w
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg]
    norm_num
    ring
  have hwr : w.re=(a:ℝ)*(-(z.re)/4) := by
    unfold w
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re]
    simp only [Complex.natCast_re,Complex.neg_re,Complex.natCast_im,zero_mul,sub_zero]
  have hs : (2*η-1)*‖w‖≤w.re := by
    rw [hw,hwr]
    have J := mul_le_mul_of_nonneg_left hZR haR.le
    linarith only [J]
  have hwL : max 1 (2*(5/4:ℝ))≤‖w‖ := by
    norm_num
    rw [hw]
    have HH := (div_le_iff₀ hb).mp HL
    have HH' := mul_le_mul_of_nonneg_left hz haR.le
    linarith only [HH,HH']
  have HPsi := HS r hr hRR t ht z hz
  have HAm := HA z hz hs x hx
  have HAm' : ‖mellinLocalAmplitude a z x‖ ≤ C' := HAm.trans (by
    unfold C'
    gcongr)
  rw [frozenMellinIntegrand_eq_local_phase ha hZ t hz₀ hη hη₁ hs hwL]
  simp only [norm_mul,Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.natCast_re,Complex.natCast_im]
  rw [show ((3/2:ℂ)).re=3/2 by norm_num]
  change Real.exp P*‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*z)‖*
    Real.exp ((a:ℝ)*(mellinBasePhase z x).re)*‖mellinLocalAmplitude a z x‖ ≤ _
  calc
    _ ≤ Real.exp P*Real.exp ((γ/2)*(a:ℝ))*Real.exp ((a:ℝ)*(S₀-γ))*C' := by gcongr
    _ = _ := by
      simp_rw [← Real.exp_add]
      have E : P+(γ/2)*(a:ℝ)+(a:ℝ)*(S₀-γ) = P+(a:ℝ)*(S₀-γ/2) := by ring
      rw [E,mul_comm]

private theorem basePhase_re_add_x (z : ℂ) (x : ℝ) :
    (mellinBasePhase z x).re = (mellinBasePhase z 0).re+z.re*x/4 := by
  have E : mellinBasePhase z x=mellinBasePhase z 0+z*(x:ℂ)/4 := by
    unfold mellinBasePhase
    simp only [Complex.ofReal_zero,add_zero,mul_one]
    ring
  rw [E,Complex.add_re,show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.mul_re]
  simp

/-- Uniform relevant-sector and strict base-phase estimates at the
ends of the local saddle rectangle. The left and right stationary
points are equally admissible; only closeness to the axial base
saddle is required. -/
theorem exists_mellinSaddle_connector_geometry {u : ℝ} (hu : u≠0)
    (huY : 0<mellinSaddleHeight+u) :
    ∃ d b B γ : ℝ, 0<d ∧ d≤1 ∧ 0<b ∧ 0≤B ∧ 0<γ ∧
      ∀ w : ℂ, w∈closedBall mellinBaseUpperSaddle d → ∀ x : ℝ, |x|≤d →
        ∀ s∈uIcc (0:ℝ) w.re,
          let z := (s:ℂ)+((w.im+u:ℝ):ℂ)*Complex.I
          b≤‖z‖ ∧ ‖z‖≤B ∧ -(1/2:ℝ)*‖z‖≤-z.re ∧
          (mellinBasePhase z x).re≤(mellinBasePhase mellinBaseUpperSaddle 0).re-γ := by
  let Y := mellinSaddleHeight+u
  let ζ := (Y:ℂ)*Complex.I
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  have hY : 0<Y := huY
  have hYa : Y≠mellinSaddleHeight := fun e => hu (by dsimp [Y] at e; linarith)
  have hζim : ζ.im=Y := by simp [ζ,Complex.mul_im]
  have hζnorm : ‖ζ‖=Y := by simp [ζ,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY]
  have hBase := mellinBasePhase_real_lt_positive_axis_max hY hYa
  let γ := (S₀-(mellinBasePhase ζ 0).re)/4
  have hγ : 0<γ := by unfold γ; linarith only [hBase]
  have hC : ContinuousAt (fun z : ℂ => (mellinBasePhase z 0).re) ζ :=
    Complex.continuous_re.continuousAt.comp
      (analyticAt_mellinBasePhase_of_im (hζim ▸ hY.ne') 0).continuousAt
  have hN : {z | (mellinBasePhase z 0).re < S₀-2*γ}∈𝓝 ζ := hC.eventually
    (gt_mem_nhds (show (mellinBasePhase ζ 0).re<S₀-2*γ by unfold γ; linarith only [hBase]))
  obtain ⟨e,he,HE⟩ := Metric.mem_nhds_iff.mp hN
  let d := min 1 (min (e/4) (min (Y/8) γ))
  have hd : 0<d := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) hγ))
  have hd₁ : d≤1 := min_le_left ..
  have hde : d≤e/4 := (min_le_right ..).trans (min_le_left ..)
  have hdY : d≤Y/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hdγ : d≤γ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨d,Y/2,Y+1+1,γ,hd,hd₁,by positivity,by positivity,hγ,?_⟩
  intro w hw x hx s hs z
  have hW : ‖w-mellinBaseUpperSaddle‖≤d := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hWre : |w.re|≤d := by
    have E : mellinBaseUpperSaddle.re=0 := by simp [mellinBaseUpperSaddle,Complex.mul_re]
    simpa only [Complex.sub_re,E,sub_zero] using (Complex.abs_re_le_norm _).trans hW
  have hWim : |w.im-mellinSaddleHeight|≤d := by
    simpa only [Complex.sub_im,mellinBaseUpperSaddle_im] using (Complex.abs_im_le_norm _).trans hW
  have hS : |s|≤d := by
    have hA : -d≤w.re ∧ w.re≤d := abs_le.mp hWre
    have H : min (0:ℝ) w.re≤s ∧ s≤max (0:ℝ) w.re := hs
    exact abs_le.mpr ⟨(le_min (by linarith only [hd]) hA.1).trans H.1,
      H.2.trans (max_le hd.le hA.2)⟩
  have hzClose : ‖z-ζ‖≤2*d := by
    have E : z-ζ=(s:ℂ)+((w.im-mellinSaddleHeight:ℝ):ℂ)*Complex.I := by
      unfold z ζ Y
      push_cast
      ring
    rw [E]
    apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hS,hWim]
  have hzBall : z∈ball ζ e := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hzClose,hde,he]
  have hf : (mellinBasePhase z 0).re<S₀-2*γ := HE hzBall
  have hzRe : z.re=s := by simp [z,Complex.add_re,Complex.mul_re]
  have hzIm : z.im=w.im+u := by simp [z]
  have hzL : Y/2≤‖z‖ := by
    have HI := (abs_le.mp hWim).1
    have H := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
    rw [hzIm] at H
    dsimp [Y] at *
    linarith only [H,HI,hdY,hY]
  have hzU : ‖z‖≤Y+1+1 := by
    have HH := (norm_sub_norm_le z ζ).trans hzClose
    rw [hζnorm] at HH
    linarith only [HH,hd₁]
  refine ⟨hzL,hzU,?_,?_⟩
  · rw [hzRe]
    linarith only [hzL,(abs_le.mp hS).2,hdY,hY]
  · rw [basePhase_re_add_x,hzRe]
    have HSX := mul_le_mul (hS.trans hd₁) (hx.trans hdγ) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at HSX
    have H := (le_abs_self (s*x)).trans HSX
    linarith only [hf,H,hγ]

/-- Integrated horizontal join at either fixed local offset, with
full-theta coefficients and uniform error under physical RR. -/
theorem eventually_frozenMellin_horizontal_connector_of_RR (T : ℝ) {u : ℝ}
    (hu : u≠0) (huY : 0<mellinSaddleHeight+u) :
    ∃ d C γ : ℝ, 0<d ∧ 0<C ∧ 0<γ ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          |mellinModePhaseCoordinate a Z t|≤d →
          ∀ w∈closedBall mellinBaseUpperSaddle d,
          ‖mellinHorizontal
            (fun z => frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z))
            0 w.re (w.im+u)‖ ≤
            C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
              (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-γ)) := by
  obtain ⟨d,b,B,γ,hd,hd₁,hb,hB,hγ,HG⟩ := exists_mellinSaddle_connector_geometry hu huY
  obtain ⟨C,hC,HC⟩ := eventually_frozenMellin_compact_phase_gap_of_RR T d hb hB
    (by norm_num : 0<(1/4:ℝ)) (by norm_num) hγ
  refine ⟨d,C,γ/2,hd,hC,half_pos hγ,?_⟩
  filter_upwards [HC] with q HQ r hr hRR t ht Z hZ a hx w hw
  let x := mellinModePhaseCoordinate a Z t
  let K := C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
    (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-γ/2))
  have hK : 0≤K := by unfold K; positivity
  have HP : ∀ s ∈ Ι (0:ℝ) w.re,
      ‖frozenMellinIntegrand (Finset.range (q+1)) q a t Z
        ((a:ℂ)*((s:ℂ)+((w.im+u:ℝ):ℂ)*Complex.I))‖≤K := by
    intro s hs
    obtain ⟨H₁,H₂,H₃,H₄⟩ := HG w hw x hx s (uIoc_subset_uIcc hs)
    apply HQ r hr hRR t ht Z hZ hx _ H₁ H₂ _ H₄
    convert H₃ using 1 <;> ring
  have H := intervalIntegral.norm_integral_le_of_norm_le_const HP
  rw [sub_zero] at H
  have hW : ‖w-mellinBaseUpperSaddle‖≤d := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hWre : |w.re|≤d := by
    have E : mellinBaseUpperSaddle.re=0 := by simp [mellinBaseUpperSaddle,Complex.mul_re]
    simpa only [Complex.sub_re,E,sub_zero] using (Complex.abs_re_le_norm _).trans hW
  exact H.trans (mul_le_of_le_one_right hK (hWre.trans hd₁))

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_compact_phase_gap_of_RR

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_horizontal_connector_of_RR
