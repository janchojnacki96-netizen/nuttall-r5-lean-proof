import Nuttall.LimitTwoMellinPhaseFactor

/-! Uniform shifted-Stirling remainder on a fixed upper disk and
the actual nonzero limiting scalar Mellin amplitude at its center. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology

noncomputable def mellinAmplitudeCenter : ℂ :=
  -mellinBaseUpperSaddle/8*(Real.sqrt (2*Real.pi):ℂ)*
    Complex.exp ((3/4:ℂ)*Complex.log (-mellinBaseUpperSaddle/4)-
      (Real.log (2/Real.pi):ℂ)/4)

theorem mellinAmplitudeCenter_ne_zero : mellinAmplitudeCenter≠0 := by
  have hS : mellinBaseUpperSaddle≠0 := by
    intro HE
    have HI := mellinBaseUpperSaddle_im
    simp [HE] at HI
    exact mellinSaddleHeight_pos.ne' HI.symm
  have hC : (Real.sqrt (2*Real.pi):ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hS) (by norm_num)) hC) (Complex.exp_ne_zero _)

private theorem mellin_local_sector_geometry {a : ℕ} (ha : 0<a) {z : ℂ}
    (hz : z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) :
    let W := (a:ℂ)*(-z/4)
    (2*(1/4:ℝ)-1)*‖W‖≤W.re ∧ (a:ℝ)*(mellinSaddleHeight/8)≤‖W‖ := by
  intro W
  let b := mellinSaddleHeight
  have hb : 0<b := mellinSaddleHeight_pos
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hDist : ‖z-mellinBaseUpperSaddle‖≤b/4 := by rw [← dist_eq_norm]; exact hz
  have hReC : mellinBaseUpperSaddle.re=0 := by simp [mellinBaseUpperSaddle,Complex.mul_re]
  have hZR : z.re≤b/4 := by
    have H := (le_abs_self (z-mellinBaseUpperSaddle).re).trans
      ((Complex.abs_re_le_norm _).trans hDist)
    rw [Complex.sub_re,hReC,sub_zero] at H
    exact H
  have hZI : 3*b/4≤z.im := by
    have hDist' : ‖mellinBaseUpperSaddle-z‖≤b/4 := by
      rwa [norm_sub_rev]
    have H := (le_abs_self (mellinBaseUpperSaddle-z).im).trans
      ((Complex.abs_im_le_norm _).trans hDist')
    rw [Complex.sub_im,mellinBaseUpperSaddle_im] at H
    change b-z.im≤b/4 at H
    linarith only [H]
  have hZN : 3*b/4≤‖z‖ := hZI.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have E : ‖W‖=(a:ℝ)*‖z‖/4 := by
    unfold W
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg]
    norm_num
    ring
  have ER : W.re=-(a:ℝ)*z.re/4 := by
    unfold W
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re]
    simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.neg_re]
    ring
  rw [E,ER]
  constructor
  · have H₁ := mul_le_mul_of_nonneg_left hZN ha'.le
    have H₂ := mul_le_mul_of_nonneg_left hZR ha'.le
    nlinarith only [H₁,H₂,mul_pos ha' hb]
  · have H := mul_le_mul_of_nonneg_left hZN ha'.le
    linarith only [H,mul_pos ha' hb]

/-- Uniform O(1/a) control for the shifted remainder on the actual
upper disk, with the precise pole-free sector built in. -/
theorem mellinLocalAmplitude_shift_remainder_le :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ a : ℕ in atTop, ∀ z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4),
      ‖gammaSectorStirlingShiftRemainder ((a:ℂ)*(-z/4)) (5/4)‖≤C/(a:ℝ) := by
  let b := mellinSaddleHeight/8
  have hb : 0<b := by unfold b; positivity [mellinSaddleHeight_pos]
  let M : ℝ := ((5/4+2)*(5/4)^2+(5/4)*(5/4+1/2)+1/(4*(1/4)))
  have hM : 0<M := by unfold M; norm_num
  refine ⟨M/b,div_pos hM hb,?_⟩
  have hTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hTop.eventually (eventually_ge_atTop ((5/2)/b)),eventually_gt_atTop (0:ℕ)]
    with a hLarge ha z hz
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  let W := (a:ℂ)*(-z/4)
  obtain ⟨HS,HN⟩ := mellin_local_sector_geometry ha hz
  change (a:ℝ)*b≤‖W‖ at HN
  have HN' : 0<‖W‖ := (mul_pos ha' hb).trans_le HN
  have HE : max 1 (2*(5/4:ℝ))≤‖W‖ := by
    norm_num
    exact ((div_le_iff₀ hb).mp hLarge).trans HN
  have H := (Gamma_pos_shift_eq_sectorStirling (η:=(1/4:ℝ)) (by norm_num)
    (by norm_num) HS (norm_pos_iff.mp HN') (by norm_num) HE).2
  change ‖gammaSectorStirlingShiftRemainder W (5/4)‖≤M/‖W‖ at H
  exact H.trans ((div_le_div_of_nonneg_left hM.le (mul_pos ha' hb) HN).trans_eq (by ring))


/-- A uniform amplitude bound on the fixed upper disk and a compact
range of mode coordinates. This supplies the local Gaussian dominator. -/
theorem mellinLocalAmplitude_norm_le_eventually (X : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ a : ℕ in atTop,
      ∀ z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4), ∀ x : ℝ,
        |x|≤X → ‖mellinLocalAmplitude a z x‖≤C := by
  obtain ⟨D,hD,HD⟩ := mellinLocalAmplitude_shift_remainder_le
  let L := 5*mellinSaddleHeight/4
  let B := (3/4)*Real.log (L/4)-(Real.log (2/Real.pi)-X)/4+D
  let C := ((L+1)/8)*Real.sqrt (2*Real.pi)*Real.exp B
  have hL : 0<L := by unfold L; positivity [mellinSaddleHeight_pos]
  have hC : 0<C := by unfold C; positivity [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  filter_upwards [HD,eventually_ge_atTop (1:ℕ)] with a HA ha z hz x hx
  have haR : 1≤(a:ℝ) := by exact_mod_cast ha
  have ha₀ : 0<(a:ℝ) := zero_lt_one.trans_le haR
  have hZ₀ : z≠0 := by
    have H := (mellin_local_sector_geometry (zero_lt_one.trans_le ha) hz).2
    intro HE
    rw [HE,neg_zero,zero_div,mul_zero,norm_zero] at H
    exact (not_le_of_gt (mul_pos ha₀ (by positivity [mellinSaddleHeight_pos]))) H
  have hZ : ‖z‖≤L := calc
    ‖z‖ = ‖(z-mellinBaseUpperSaddle)+mellinBaseUpperSaddle‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-mellinBaseUpperSaddle‖+‖mellinBaseUpperSaddle‖ := norm_add_le _ _
    _ ≤ mellinSaddleHeight/4+mellinSaddleHeight := by
      apply add_le_add (by rw [← dist_eq_norm]; exact hz)
      simp [mellinBaseUpperSaddle,abs_of_pos mellinSaddleHeight_pos]
    _ = _ := by unfold L; ring
  have hAinv : ‖(a:ℂ)⁻¹‖≤1 := by
    rw [norm_inv,Complex.norm_natCast,inv_le_one₀ ha₀]
    exact haR
  have hZ4 : ‖-z/4‖≤L/4 := by
    rw [norm_div,norm_neg]
    norm_num
    exact div_le_div_of_nonneg_right hZ (by norm_num)
  have hLog : Real.log ‖-z/4‖ ≤ Real.log (L/4) :=
    Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (neg_ne_zero.mpr hZ₀) (by norm_num))) hZ4
  have hE : (gammaSectorStirlingShiftRemainder ((a:ℂ)*(-z/4)) (5/4)).re≤D := by
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((HA z hz).trans ?_))
    exact (div_le_iff₀ ha₀).mpr (by nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr haR)])
  have hX : -X≤x := by linarith only [neg_le_abs x,hx]
  unfold mellinLocalAmplitude C
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.add_re,Complex.sub_re,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have Hlin : ‖-(z+(a:ℂ)⁻¹)/8‖≤(L+1)/8 := by
    rw [norm_div,norm_neg]
    norm_num
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hZ hAinv)) (by norm_num)
  apply mul_le_mul (mul_le_mul_of_nonneg_right Hlin (Real.sqrt_nonneg _)) _
    (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  rw [show (3/4:ℂ)=((3/4:ℝ):ℂ) by norm_num, Complex.mul_re,
    show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re,Complex.log_re]
  unfold B
  norm_num
  rw [norm_div,norm_neg] at hLog
  norm_num at hLog
  linarith only [hLog,hE,hX]


set_option maxHeartbeats 800000 in
/-- The extracted amplitude is continuous on the upper disk for all
large a. The proof uses the actual Gamma quotient in the valid sector,
so no measurable root labeling or differentiated shifted series is
needed. -/
theorem mellinLocalAmplitude_continuousOn_eventually :
    ∀ᶠ a : ℕ in atTop, ∀ x : ℝ,
      ContinuousOn (fun z => mellinLocalAmplitude a z x)
        (closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) := by
  let b := mellinSaddleHeight/8
  have hb : 0<b := by unfold b; positivity [mellinSaddleHeight_pos]
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((5/2)/b)),eventually_gt_atTop (0:ℕ)] with a hLarge ha x
  intro z hz
  let W (z : ℂ) := (a:ℂ)*(-z/4)
  let s : ℝ := 5/4
  let C : ℂ := (Real.sqrt (2*Real.pi):ℂ)
  let P (z : ℂ) := (W z+(s:ℂ)-1/2)*Complex.log (W z)-W z
  let Q (z : ℂ) := Complex.Gamma (W z+(s:ℂ))/(C*Complex.exp (P z))
  have hAr : 0<(a:ℝ) := by exact_mod_cast ha
  have hAC : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hC : C≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
  have hW (v : ℂ) (hv : v∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) :
      (2*(1/4:ℝ)-1)*‖W v‖≤(W v).re ∧
      max 1 (2*(5/4:ℝ))≤‖W v‖ ∧ W v≠0 := by
    obtain ⟨HS,HN⟩ := mellin_local_sector_geometry ha hv
    have HN' : 0<‖W v‖ := (mul_pos hAr hb).trans_le HN
    exact ⟨HS,by norm_num; exact ((div_le_iff₀ hb).mp hLarge).trans HN,norm_pos_iff.mp HN'⟩
  have hSlitW : W z∈slitPlane := by
    have H := hW z hz
    simpa using translated_slit_of_sector (u:=(0:ℝ)) (by norm_num : 0<(1/4:ℝ))
      (by norm_num) H.1 H.2.2 le_rfl
  have hSlit : W z+(s:ℂ)∈slitPlane := by
    have H := hW z hz
    exact translated_slit_of_sector (u:=s) (by norm_num : 0<(1/4:ℝ))
      (by norm_num) H.1 H.2.2 (by unfold s; norm_num)
  have hSlitZ : -z/4∈slitPlane := by
    rw [mem_slitPlane_iff] at hSlitW ⊢
    change 0<((a:ℂ)*(-z/4)).re ∨ ((a:ℂ)*(-z/4)).im≠0 at hSlitW
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero,add_zero] at hSlitW
    exact hSlitW.elim (fun h => Or.inl (pos_of_mul_pos_right h hAr.le))
      (fun h => Or.inr (mul_ne_zero_iff.mp h).2)
  have hCW : Continuous W := by unfold W; fun_prop
  have hCWZ : ContinuousAt (fun z : ℂ => W z+(s:ℂ)) z :=
    (hCW.add continuous_const).continuousAt
  have hCG : ContinuousAt Complex.Gamma (W z+(s:ℂ)) := by
    apply (Complex.differentiableAt_Gamma _ ?_).continuousAt
    intro n hn
    rw [hn,mem_slitPlane_iff] at hSlit
    simp at hSlit
    exact (not_lt_of_ge (by positivity : (0:ℝ)≤n)) hSlit
  have hCP : ContinuousAt P z := by
    unfold P
    exact (hCWZ.sub continuousAt_const).mul
      ((Complex.hasDerivAt_log hSlitW).continuousAt.comp hCW.continuousAt) |>.sub hCW.continuousAt
  have hCQ : ContinuousAt Q z :=
    (ContinuousAt.comp (f:=fun v : ℂ => W v+(s:ℂ)) hCG hCWZ).div (hCP.cexp.const_mul C) (mul_ne_zero hC (Complex.exp_ne_zero _))
  have hCLog : ContinuousAt (fun z : ℂ => Complex.log (-z/4)) z :=
    ContinuousAt.comp (f:=fun z : ℂ => -z/4) (Complex.hasDerivAt_log hSlitZ).continuousAt (by fun_prop)
  let A (z : ℂ) := -(z+(a:ℂ)⁻¹)/8*C*
    Complex.exp ((3/4:ℂ)*Complex.log (-z/4)-((Real.log (2/Real.pi):ℂ)+(x:ℂ))/4)
  have hCA : ContinuousAt A z := by
    unfold A
    apply ContinuousAt.mul (by fun_prop)
    exact ((hCLog.const_mul (3/4:ℂ)).sub continuousAt_const).cexp

  have HQA (v : ℂ) (hv : v∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) :
      mellinLocalAmplitude a v x = A v*Q v := by
    have H := hW v hv
    obtain ⟨HE,_⟩ := Gamma_pos_shift_eq_sectorStirling (by norm_num : 0<(1/4:ℝ))
      (by norm_num) H.1 H.2.2 (by norm_num) H.2.1
    have HQ : Q v = Complex.exp (gammaSectorStirlingShiftRemainder (W v) s) := by
      unfold Q P s C
      rw [HE,Complex.exp_add,← mul_assoc,mul_div_cancel_left₀ _
        (mul_ne_zero hC (Complex.exp_ne_zero _))]
    rw [HQ]
    unfold A mellinLocalAmplitude W s C
    rw [Complex.exp_add]
    ring
  exact ((hCA.mul hCQ).continuousWithinAt).congr_of_mem HQA hz

/-- At any sequence of physical spectral positions tending to the
upper base saddle and mode coordinates tending to zero, the actual
scalar amplitude tends to its explicit nonzero limit. -/
theorem tendsto_mellinLocalAmplitude_center {ι : Type*} {l : Filter ι}
    {a : ι → ℕ} (ha : Tendsto a l atTop) {z : ι → ℂ}
    (hz : Tendsto z l (𝓝 mellinBaseUpperSaddle)) {x : ι → ℝ} (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => mellinLocalAmplitude (a i) (z i) (x i)) l (𝓝 mellinAmplitudeCenter) := by
  have hRad : 0<mellinSaddleHeight/4 := by positivity [mellinSaddleHeight_pos]
  obtain ⟨C,hC,HC⟩ := mellinLocalAmplitude_shift_remainder_le
  have HN := hz.eventually (closedBall_mem_nhds mellinBaseUpperSaddle hRad)
  have HBound : ∀ᶠ i in l,
      ‖gammaSectorStirlingShiftRemainder ((a i:ℂ)*(-z i/4)) (5/4)‖ ≤ C/(a i:ℝ) := by
    filter_upwards [ha.eventually HC,HN] with i hi hz'
    exact hi _ hz'
  have hA := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ha
  have Hinv : Tendsto (fun i => (a i:ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hA
  have HErr : Tendsto (fun i => gammaSectorStirlingShiftRemainder ((a i:ℂ)*(-z i/4)) (5/4)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) HBound
    simpa [div_eq_mul_inv] using Hinv.const_mul C
  have hInv : Tendsto (fun i => (a i:ℂ)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp Hinv
  have hX : Tendsto (fun i => (x i:ℂ)) l (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hx
  have hLslit : -mellinBaseUpperSaddle/4∈slitPlane := by
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.neg_im,
      mellinBaseUpperSaddle_im]
    exact div_ne_zero (neg_ne_zero.mpr mellinSaddleHeight_pos.ne') (by norm_num)
  have Hlog : Tendsto (fun i => Complex.log (-z i/4)) l
      (𝓝 (Complex.log (-mellinBaseUpperSaddle/4))) :=
    (Complex.hasDerivAt_log hLslit).continuousAt.tendsto.comp (hz.neg.div_const 4)
  have Hexp := (Complex.continuous_exp.tendsto _).comp
    ((((Hlog.const_mul (3/4:ℂ)).sub ((hX.const_add (Real.log (2/Real.pi):ℂ)).div_const 4))).add HErr)
  have HF := (((hz.add hInv).neg.div_const 8).mul_const (Real.sqrt (2*Real.pi):ℂ)).mul Hexp
  simpa [mellinLocalAmplitude,mellinAmplitudeCenter,Function.comp_def] using HF

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_mellinLocalAmplitude_center
