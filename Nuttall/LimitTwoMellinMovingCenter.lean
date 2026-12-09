import Nuttall.LimitTwoMellinAxialTime

/-! Uniform control of both coordinates of the actual moving axial
center. Time regularity is a consequence, not a new saddle assumption. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

private theorem abs_difference_stationary_pair {B : ℝ → ℝ → ℂ} {S A : Set ℝ}
    {κ U L s t y v x X : ℝ} (hκ : 0<κ) (hU : 0≤U)
    (hs : s∈S) (ht : t∈S) (hy : y∈A) (hv : v∈A)
    (hSep : ∀ j∈S, ∀ u∈A, ∀ w∈A, u<w → κ*(w-u)≤(B j w).im-(B j u).im)
    (hSpec : ∀ j∈S, ∀ u∈A, ∀ w∈A, ‖B j w-B j u‖≤U*|w-u|)
    (hTime : ∀ w∈A, ∀ j∈S, ∀ k∈S, ‖B k w-B j w‖≤L*|k-j|)
    (hBs : B s y+(x:ℂ)/4=0) (hBt : B t v+(X:ℂ)/4=0) :
    |v-y|≤(L/κ)*|t-s| ∧ |X-x|≤4*(U/κ+1)*L*|t-s| := by
  have Eim (z : ℝ) : ((z:ℂ)/4).im=0 := by
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.ofReal_im,zero_div]
  have Ere (z : ℝ) : ((z:ℂ)/4).re=z/4 := by
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.ofReal_re]
  have hBsy : (B s y).im=0 := by
    have H := congrArg Complex.im hBs
    rwa [Complex.add_im,Eim,add_zero,Complex.zero_im] at H
  have hBtv : (B t v).im=0 := by
    have H := congrArg Complex.im hBt
    rwa [Complex.add_im,Eim,add_zero,Complex.zero_im] at H
  have Hstep : κ*|v-y|≤L*|t-s| := by
    rcases lt_trichotomy y v with h|rfl|h
    · have H := hSep s hs y hy v hv h
      have H' := (Complex.abs_im_le_norm (B s v-B t v)).trans (hTime v hv t ht s hs)
      rw [Complex.sub_im,hBtv,sub_zero,abs_sub_comm s t] at H'
      rw [hBsy,sub_zero] at H
      rw [abs_of_pos (sub_pos.mpr h)]
      exact H.trans ((le_abs_self _).trans H')
    · have H := hTime y hy s hs t ht
      rw [sub_self,abs_zero,mul_zero]
      exact (norm_nonneg _).trans H
    · have H := hSep t ht v hv y hy h
      have H' := (Complex.abs_im_le_norm (B t y-B s y)).trans (hTime y hy s hs t ht)
      rw [Complex.sub_im,hBsy,sub_zero] at H'
      rw [hBtv,sub_zero] at H
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
      exact H.trans ((le_abs_self _).trans H')
  have Hy : |v-y|≤(L/κ)*|t-s| := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ).mpr
    simpa only [mul_comm κ] using Hstep
  have hsx := congrArg Complex.re hBs
  have htx := congrArg Complex.re hBt
  rw [Complex.add_re,Ere,Complex.zero_re] at hsx htx
  have HX : X-x=-4*(B t v-B s y).re := by
    rw [Complex.sub_re]
    linarith only [hsx,htx]
  have HH : ‖B t v-B s y‖≤U*|v-y|+L*|t-s| :=
    (norm_sub_le_norm_sub_add_norm_sub _ (B t y) _).trans
      (add_le_add (hSpec t ht y hy v hv) (hTime y hy s hs t ht))
  refine ⟨Hy,?_⟩
  rw [HX,abs_mul,show |(-4:ℝ)|=4 by norm_num]
  have H := (abs_re_le_norm (B t v-B s y)).trans
    (HH.trans (add_le_add_left (mul_le_mul_of_nonneg_left Hy hU) _))
  exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring)

theorem eventually_mellinAxial_moving_center_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ d C : ℝ, 0<d ∧ d≤ε ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
      ∃ y x : ℝ → ℝ,
        (∀ t∈Ioc (0:ℝ) T, y t∈Icc (mellinSaddleHeight-d) (mellinSaddleHeight+d) ∧
          |x t|≤ε ∧ mellinPerturbedPhaseZ q t (x t) (((y t):ℂ)*Complex.I)=0) ∧
        ∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
          |y t-y s|≤C/Real.log q*|t-s| ∧
          |x t-x s|≤C/Real.log q*|t-s| := by
  obtain ⟨R,κ,M,hR,hκ,hM,HB⟩ := eventually_mellinPerturbedPhase_curvature_and_third_of_RR T
  let c := mellinSaddleHeight/2
  let ε₀ := min ε (min R (c/2))
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hε₀ : 0<ε₀ := lt_min hε (lt_min hR (half_pos hc))
  obtain ⟨d,hd,hdε₀,HC⟩ := eventually_mellinAxial_stationary_of_RR T ε₀ hε₀
  obtain ⟨D,hD,HD⟩ := eventually_mellinPerturbedPhaseZ_time_lipschitz_of_RR T c hc
  obtain ⟨K,hK,HK⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  let U := c⁻¹^2+c⁻¹/4+1
  have hU : 0<U := by unfold U; positivity
  let C := max (D/κ) (4*(U/κ+1)*D)
  have hC : 0<C := (div_pos hD hκ).trans_le (le_max_left ..)
  refine ⟨d,C,hd,hdε₀.trans (min_le_left ..),hC,?_⟩
  filter_upwards [HB,HC,HD,HK,eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,
    eventually_thetaJacobiRootMass_le_of_RR T (1/K) (by positivity),eventually_criticalFloor_bounds]
    with q HBq HCq HDq HKq HStrip HMass HF r hr hRR
  let Y := mellinSaddleHeight
  let A := Icc (Y-d) (Y+d)
  let S := Ioc (0:ℝ) T
  let B (t y : ℝ) := mellinPerturbedPhaseZ q t 0 ((y:ℂ)*Complex.I)
  let a := criticalWindowRadius q
  let L := D/Real.log (q:ℝ)
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from
    zero_lt_one.trans_le HF.2.2.1)
  have hL : 0<Real.log (q:ℝ) := zero_lt_one.trans_le HF.1
  have hdR : d≤R := hdε₀.trans ((min_le_right ..).trans (min_le_left ..))
  have hdc : d≤c/2 := hdε₀.trans ((min_le_right ..).trans (min_le_right ..))
  have Hgeo (y : ℝ) (hy : y∈A) : c≤|y| ∧ ((y:ℂ)*Complex.I)∈closedBall mellinBaseUpperSaddle R := by
    refine ⟨?_,?_⟩
    · have HY : Y=2*c := by unfold Y c; ring
      have H : Y-d≤y := hy.1
      linarith only [HY,H,le_abs_self y,hdc,hc]
    · rw [mem_closedBall,axial_distance_center]
      apply (abs_le.mpr _).trans hdR
      exact ⟨by linarith only [show Y-d≤y from hy.1],by linarith only [show y≤Y+d from hy.2]⟩
  have hSep : ∀ j∈S, ∀ u∈A, ∀ v∈A, u<v → κ*(v-u)≤(B j v).im-(B j u).im := by
    intro j hj u hu v hv huv
    apply real_diff_ge_of_deriv_ge huv
    intro y hy
    have hyA : y∈A := ⟨hu.1.trans hy.1,hy.2.trans hv.2⟩
    refine ⟨_,mellinAxial_im_hasDerivAt hc ha (Hgeo y hyA).1 (HStrip r hr hRR j hj),?_⟩
    exact (HBq r hr hRR j hj 0 _ (Hgeo y hyA).2).1
  have hSpec : ∀ j∈S, ∀ u∈A, ∀ v∈A, ‖B j v-B j u‖≤U*|v-u| := by
    intro j hj u hu v hv
    have H₁ (y : ℝ) (hy : y∈A) : HasDerivWithinAt (B j)
        (iteratedDeriv 2 (mellinPerturbedPhase q j 0) ((y:ℂ)*Complex.I)*Complex.I) A y :=
      (mellinAxial_hasDerivAt hc ha (Hgeo y hy).1 (HStrip r hr hRR j hj)).hasDerivWithinAt
    have H₂ (y : ℝ) (hy : y∈A) :
        ‖iteratedDeriv 2 (mellinPerturbedPhase q j 0) ((y:ℂ)*Complex.I)*Complex.I‖≤U := by
      let z := (y:ℂ)*Complex.I
      have hz : c≤|z.im| := by simpa [z] using (Hgeo y hy).1
      have hz₀ : z.im≠0 := abs_pos.mp (hc.trans_le hz)
      have hzN : c≤‖z‖ := hz.trans (Complex.abs_im_le_norm _)
      have hzPos : 0<‖z‖ := hc.trans_le hzN
      rw [norm_mul,Complex.norm_I,mul_one,
        iteratedDeriv_mellinPerturbedPhase hc ha hz (HStrip r hr hRR j hj) (by norm_num : 0<(2:ℕ)),
        iteratedDeriv_mellinBasePhase_two hz₀]
      have H := (HKq r hr hRR j hj z hz).2
      have HM := HMass r hr hRR j hj
      have HLog : ‖iteratedDeriv 2 (thetaMellinCanonicalLog q j) z/(a:ℂ)‖≤1 := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ ha,one_mul]
        have E : K*(1/K*(a:ℝ))=(a:ℝ) := by field_simp
        exact H.trans ((mul_le_mul_of_nonneg_left HM hK.le).trans_eq E)
      have HBase : ‖mellinBasePhaseZZ z‖≤c⁻¹^2+c⁻¹/4 := by
        unfold mellinBasePhaseZZ
        apply (norm_sub_le ..).trans
        rw [norm_neg,norm_pow,norm_inv,norm_div,norm_inv,show ‖(4:ℂ)‖=4 by norm_num]
        have Hinv := (inv_le_inv₀ hzPos hc).2 hzN
        gcongr
      exact (norm_add_le ..).trans (add_le_add HBase HLog)
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H₁ H₂ (convex_Icc ..) hu hv).trans_eq
      (by rw [Real.norm_eq_abs])
  have hTime : ∀ w∈A, ∀ j∈S, ∀ k∈S, ‖B k w-B j w‖≤L*|k-j| := by
    intro w hw j hj k hk
    exact HDq r hr hRR _ (by simpa using (Hgeo w hw).1) 0 j hj k hk
  have Hany (t : S) : ∃ p : ℝ × ℝ, p.1∈A ∧ |p.2|≤ε₀ ∧
      mellinPerturbedPhaseZ q t p.2 ((p.1:ℂ)*Complex.I)=0 := by
    obtain ⟨y,hy,x,hx,H,_⟩ := HCq r hr hRR t t.2
    exact ⟨(y,x),hy,hx,H⟩
  choose P HP using Hany
  let y (t : ℝ) : ℝ := if h : t∈S then (P ⟨t,h⟩).1 else 0
  let x (t : ℝ) : ℝ := if h : t∈S then (P ⟨t,h⟩).2 else 0
  have hData (t : ℝ) (ht : t∈S) : y t∈A ∧ |x t|≤ε₀ ∧ mellinPerturbedPhaseZ q t (x t)
    (((y t):ℂ)*Complex.I)=0 := by simpa [y,x,ht] using HP ⟨t,ht⟩
  refine ⟨y,x,?_,?_⟩
  · intro t ht
    have H := hData t ht
    exact ⟨H.1,H.2.1.trans (min_le_left ..),H.2.2⟩
  · intro s hs t ht
    obtain ⟨hy,_,HY⟩ := hData s hs
    obtain ⟨hv,_,HV⟩ := hData t ht
    rw [mellinPerturbedPhaseZ_x_shift] at HY HV
    obtain ⟨JY,JX⟩ := abs_difference_stationary_pair hκ hU.le hs ht hy hv hSep hSpec hTime HY HV
    have HYc : (L/κ)*|t-s|≤C/Real.log (q:ℝ)*|t-s| := by
      have H := div_le_div_of_nonneg_right (le_max_left (D/κ) (4*(U/κ+1)*D)) hL.le
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      convert H using 1 <;> unfold L <;> ring
    have HXc : 4*(U/κ+1)*L*|t-s|≤C/Real.log (q:ℝ)*|t-s| := by
      have H := div_le_div_of_nonneg_right (le_max_right (D/κ) (4*(U/κ+1)*D)) hL.le
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      convert H using 1 <;> unfold L <;> ring
    exact ⟨JY.trans HYc,JX.trans HXc⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinAxial_moving_center_of_RR
