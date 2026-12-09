import Nuttall.LimitTwoMellinNormalizedSign
import Nuttall.LimitTwoMellinWindowIntervals
import Nuttall.LimitTwoReduction

/-! The signed Mellin windows for the actual critical family. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped BigOperators Topology

private theorem base_height_gt_two : 2<mellinSaddleHeight := by
  unfold mellinSaddleHeight
  apply (lt_div_iff₀ Real.pi_pos).mpr
  linarith only [Real.pi_lt_four]

private theorem mode_cutoffs_agree_inside {q a n : ℕ} {t c d : ℝ} (hn : 0<n)
    (hx : |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<c)
    (hy : |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<d) :
    maskedNearThetaMode (Finset.range (q+1)) q a n t c =
      maskedNearThetaMode (Finset.range (q+1)) q a n t d := by
  have E : (n:ℝ)^2*Real.pi*Real.exp (4*t)=Real.pi*Real.exp (4*t)*(n:ℝ)^2 := by ring
  unfold mellinModePhaseCoordinate at hx hy
  rw [E] at hx hy
  unfold maskedNearThetaMode
  rw [if_pos ⟨hn,hx⟩,if_pos ⟨hn,hy⟩]

set_option maxHeartbeats 1200000 in
/-- Actual lower-bound exclusion at the ranks of §13. All window
data here are constructed from the fixed physical theta mode
operator, starting from the hypothetical RR only. -/
theorem eventually_not_reverseSignRegular_theta_critical_window :
    ∀ᶠ q : ℕ in atTop, ¬reverseSignRegular (psi (2*q)) (limitTwoWindow q) := by
  let G := ‖mellinGaussianCoefficient‖
  let γ := 1/(1+(Real.pi/2)^2)
  let A := 3*γ/4
  let B := 5*γ/4
  let K := A/4
  have hG : 0<G := norm_pos_iff.mpr mellinGaussianCoefficient_ne_zero
  have hγ : 0<γ := by unfold γ; positivity
  have hA : 0<A := by unfold A; positivity
  have hB : B≤2*A := by unfold A B; linarith only [hγ]
  have hK : 0<K := by unfold K; positivity
  let εRem := G/(8*Real.pi)
  have hεRem : 0<εRem := by unfold εRem; positivity [Real.pi_pos]
  obtain ⟨C,hC,HU⟩ := exists_actual_maskedNearThetaMode_universal_upper
  let εSum := εRem/C
  have hεSum : 0<εSum := div_pos hεRem hC
  obtain ⟨μ₀,hμ₀,Hsum⟩ := exists_mellin_finite_gaussian_neighbors_budget εSum hεSum
  let η := min (1/(Real.pi*Real.exp 4)) (Real.sqrt (K/μ₀))
  have hη : 0<η := lt_min (by positivity [Real.pi_pos]) (Real.sqrt_pos.mpr (div_pos hK hμ₀))
  have hηK : η≤Real.sqrt (K/μ₀) := min_le_right ..
  have hηT : η≤1/(Real.pi*Real.exp 4) := min_le_left ..
  let τ := Real.log (2/(Real.pi^2*η^2))/4
  let t₀ := τ-1
  let T := τ+12
  have htau : 1<τ := by
    unfold τ
    have Hη : Real.pi*η≤(Real.exp 4)⁻¹ := by
      have H := mul_le_mul_of_nonneg_left hηT Real.pi_pos.le
      exact H.trans_eq (by field_simp [Real.pi_ne_zero])
    have J : Real.exp 4*(Real.pi^2*η^2)<2 := by
      have H := pow_le_pow_left₀ (by positivity : 0≤Real.pi*η) Hη 2
      have H' := mul_le_mul_of_nonneg_left H (Real.exp_pos 4).le
      have E : Real.exp 4*((Real.exp 4)⁻¹)^2=(Real.exp 4)⁻¹ := by
        field_simp [Real.exp_ne_zero]
      rw [E,mul_pow] at H'
      have H'' : (Real.exp 4)⁻¹≤1 :=
        (inv_le_one₀ (Real.exp_pos 4)).mpr (Real.one_le_exp (by norm_num))
      linarith only [H',H'']
    have P := (lt_div_iff₀ (by positivity [Real.pi_pos] : 0<Real.pi^2*η^2)).mpr J
    have L := Real.log_lt_log (Real.exp_pos 4) P
    rw [Real.log_exp] at L
    linarith only [L]
  have ht₀ : 0<t₀ := sub_pos.mpr htau
  have htT : t₀≤T := by unfold t₀ T; linarith
  obtain ⟨dU,hdU,HU⟩ := HU T
  obtain ⟨ηC,R,hηC,hR,HC⟩ := eventually_mellinActualEnvelope_curvature_fixed_with_margin_of_RR T dU hdU
  let εP := min (R/2) ((mellinSaddleHeight-2)/4)
  have hεP : 0<εP := lt_min (half_pos hR) (by linarith only [base_height_gt_two])
  have hεPR : εP≤R := (min_le_left ..).trans (by linarith only [hR])
  have hεPh : εP≤(mellinSaddleHeight-2)/4 := min_le_right ..
  obtain ⟨ηP,CP,hηP,hCP,HP⟩ := eventually_mellinModeAngle_speed_of_RR T εP hεP
  let β := min dU (min ηC (min ηP (Real.log (4/3))))
  have hβ : 0<β := lt_min hdU (lt_min hηC (lt_min hηP (Real.log_pos (by norm_num))))
  have hβU : β≤dU := min_le_left ..
  have hβC : β≤ηC := (min_le_right ..).trans (min_le_left ..)
  have hβP : β≤ηP := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hβLog : β≤Real.log (4/3) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨dR,hdR,HR⟩ := eventually_criticalFamily_relative_near_remainder_of_RR ht₀ htT hβ hεRem
  obtain ⟨dN,hdN,HN⟩ := eventually_mellinNearCosineResidual_small_of_RR T β (G/4) hβ (by positivity)
  let dSmall := min dR (min dN (R/2))
  have hdSmall : 0<dSmall := lt_min hdR (lt_min hdN (half_pos hR))
  have hdSR : dSmall≤dR := min_le_left ..
  have hdSN : dSmall≤dN := (min_le_right ..).trans (min_le_left ..)
  have hdSRef : dSmall≤R := (min_le_right ..).trans ((min_le_right ..).trans (by linarith only [hR]))
  obtain ⟨ηSmall,RSmall,hηSmall,hRSmall,Hsmall⟩ :=
    eventually_mellinActualEnvelope_strict_concavity_with_margin_of_RR T dSmall hdSmall
  let δ := min (β/2) (min ηSmall (min dR dN))
  have hδ : 0<δ := lt_min (half_pos hβ) (lt_min hηSmall (lt_min hdR hdN))
  have hδβ : δ<β := (min_le_left ..).trans_lt (half_lt_self hβ)
  have hδSmall : δ≤ηSmall := (min_le_right ..).trans (min_le_left ..)
  have hδR : δ≤dR := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hδN : δ≤dN := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  let εX := min (1/4) (min (δ/2) R)
  have hεX : 0<εX := lt_min (by norm_num) (lt_min (half_pos hδ) hR)
  obtain ⟨dX,CX,hdX,hdεX,hCX,HX⟩ := eventually_mellinAxial_moving_center_of_RR T εX hεX
  have hεX0 : εX≤1/4 := min_le_left ..
  have hεXδ : εX≤δ/2 := (min_le_right ..).trans (min_le_left ..)
  have hεXR : εX≤R := (min_le_right ..).trans (min_le_right ..)
  let ηMin := η*Real.exp (-20)
  have hηMin : 0<ηMin := by unfold ηMin; positivity
  have Hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have Haha := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp tendsto_criticalWindowRadius_atTop
  have Hsqrt := Real.tendsto_sqrt_atTop.comp Haha
  have HMin := (tendsto_const_mul_atTop_of_pos hηMin).mpr Hsqrt
  have hGap : 0<(mellinSaddleHeight-2)/4 := by linarith only [base_height_gt_two]
  have hPhaseQ : ∀ᶠ q : ℕ in atTop, CP/Real.log (q:ℝ)≤(mellinSaddleHeight-2)/4 := by
    filter_upwards [Hlog.eventually (eventually_ge_atTop (CP/((mellinSaddleHeight-2)/4)))]
      with q hq
    have hL : 0<Real.log (q:ℝ) := (div_pos hCP hGap).trans_le hq
    apply (div_le_iff₀ hL).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hGap).mp hq
  have hCenterQ : ∀ᶠ q : ℕ in atTop, CX/Real.log (q:ℝ)≤1 := by
    filter_upwards [Hlog.eventually (eventually_ge_atTop CX)] with q hq
    exact (div_le_one (hCX.trans_le hq)).mpr hq
  filter_upwards [HU,HC,HP,HR,HN,Hsmall,HX,eventually_criticalWindowRadius_le,
    eventually_criticalFloor_bounds,hPhaseQ,hCenterQ,eventually_mellinSaddleFactor_norm_pos_of_RR T,
    Hsqrt.eventually (eventually_gt_atTop (8*η)),Hsqrt.eventually (eventually_gt_atTop 4),
    HMin.eventually (eventually_ge_atTop 1),HMin.eventually (eventually_ge_atTop (1/δ))]
    with q HUq HCq HPq HRq HNq Hsmall_q HXq haQ HF hPQ hXQ Hnorm h8 h4 hMin hLarge
  let a := criticalWindowRadius q
  let r := limitTwoWindow q
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  change ¬reverseSignRegular (psi (2*q)) r
  intro hRR
  have hr : q+1<r := by unfold r limitTwoWindow; omega
  obtain ⟨y,xStar,Hcenter,Hmove⟩ := HXq r hr hRR
  have Hcent (t : ℝ) (ht : t∈Icc t₀ T) : |xStar t|≤1/4 :=
    (Hcenter t ⟨ht₀.trans_le ht.1,ht.2⟩).2.1.trans hεX0
  have Hmove₁ (s t : ℝ) (hs : s∈Icc t₀ T) (ht : t∈Icc t₀ T) :
      |xStar t-xStar s|≤|t-s| := by
    exact ((Hmove s ⟨ht₀.trans_le hs.1,hs.2⟩ t ⟨ht₀.trans_le ht.1,ht.2⟩).2).trans
      (mul_le_of_le_one_left (abs_nonneg _) hXQ)
  let N := ⌈η*Real.exp (-20)*Real.sqrt (a:ℝ)⌉₊
  let M := ⌊η*Real.sqrt (a:ℝ)⌋₊
  let m := M+1-N
  obtain ⟨hN,hNM,hcard,hHarm⟩ := phaseWindow_mode_budget hη (a:=a) hMin h8 h4
  let n (i : Fin m) := N+i.val
  have hn (i : Fin m) : 0<n i := by unfold n; omega
  have hBand (i : Fin m) : ηMin*Real.sqrt (a:ℝ)≤(n i:ℝ) ∧ (n i:ℝ)≤η*Real.sqrt (a:ℝ) := by
    have H₁ : (N:ℝ)≤(n i:ℝ) := by
      exact_mod_cast (show N≤n i by unfold n; omega)
    have H₂ : (n i:ℝ)≤M := by
      have H := i.isLt
      change i.val<M+1-N at H
      exact_mod_cast (show n i≤M by unfold n; omega)
    unfold ηMin
    exact ⟨(Nat.le_ceil _).trans H₁,H₂.trans (Nat.floor_le (by positivity))⟩
  have hex (i : Fin m) :
      ∃ l∈Ioo t₀ T, ∃ u∈Ioo t₀ T, l<u ∧
        Icc l u⊆mellinModeWindow a (n i) xStar ∧ 1/(5*(n i:ℝ))≤u-l := by
    obtain ⟨hL,hU⟩ := mellin_reference_time_band hη ha (hn i) (hBand i).1 (hBand i).2
    exact exists_mellinModeWindow_interval ha (hn i)
      ⟨by dsimp [t₀,τ]; linarith only [hL],by dsimp [T,τ]; linarith only [hU]⟩
      Hcent (fun s hs t ht => Hmove₁ s t hs ht)
  choose l hl u hu hlu Hwin Hlen using hex
  let Z (i : Fin m) := (n i:ℝ)^2*Real.pi
  let X (i : Fin m) (t : ℝ) := mellinModePhaseCoordinate a (Z i) t
  have Hphase (i : Fin m) : ∃ w : ℝ → ℂ, ∀ t∈Ioo 0 T, |X i t|<ηP →
      mellinPerturbedPhaseZ q t (X i t) (w t)=0 ∧ ‖w t-mellinBaseUpperSaddle‖≤εP ∧
      ∃ v : ℝ, HasDerivAt (fun s => mellinModeUnwrappedAngle q s (X i s) (w s)) ((a:ℝ)*v) t ∧
        |v-mellinSaddleHeight|≤εP+CP/Real.log q := by
    have hN : 0<(n i:ℝ) := by exact_mod_cast hn i
    exact HPq r hr hRR (Z i) (by unfold Z; positivity)
  choose wP HwP using Hphase
  let θ (i : Fin m) (t : ℝ) := mellinModeUnwrappedAngle q t (X i t) (wP i t)
  let Amp (i : Fin m) (t : ℝ) := mellinPrincipalRealAmplitude q (n i) t (wP i t)
  have hTime (i : Fin m) (t : ℝ) (ht : t∈Icc (l i) (u i)) : t∈Ioo 0 T := by
    exact ⟨(ht₀.trans (hl i).1).trans_le ht.1,ht.2.trans_lt (hu i).2⟩
  have hXt (i : Fin m) (t : ℝ) (ht : t∈Icc (l i) (u i)) : |X i t|≤δ := by
    have htime := hTime i t ht
    have H := (Hcenter t ⟨ht₀.trans ((hl i).1.trans_le ht.1),htime.2.le⟩).2.1
    have HW : |X i t-xStar t|≤1/(2*(n i:ℝ)) := Hwin i ht
    have HHn : 1/δ≤(n i:ℝ) := hLarge.trans (hBand i).1
    have Hδ : 1/(2*(n i:ℝ))≤δ/2 := by
      have hN : 0<(n i:ℝ) := by exact_mod_cast hn i
      apply (div_le_iff₀ (by positivity)).mpr
      have J := (div_le_iff₀ hδ).mp HHn
      linarith only [J]
    have E : X i t=(X i t-xStar t)+xStar t := by ring
    rw [E]
    exact (abs_add_le ..).trans (by linarith only [HW,H,Hδ,hεXδ])
  have Hθ (i : Fin m) (t : ℝ) (ht : t∈Icc (l i) (u i)) :
      ∃ D : ℝ, HasDerivAt (θ i) D t ∧ 2*(a:ℝ)≤D := by
    obtain ⟨_,_,v,hv,HV⟩ := HwP i t (hTime i t ht) ((hXt i t ht).trans_lt (hδβ.trans_le hβP))
    have Hv : (2:ℝ)≤v := by
      linarith only [(abs_le.mp HV).1,hPQ,hεPh,base_height_gt_two]
    refine ⟨(a:ℝ)*v,hv,?_⟩
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left Hv (Nat.cast_nonneg a : 0≤(a:ℝ))
  have hh (i : Fin m) (t : ℝ) (ht : t∈Icc (l i) (u i)) :
      0<Amp i t ∧ |criticalFamily (2*q) q a t/Amp i t-Real.cos (θ i t)|<1 := by
    have htime := hTime i t ht
    have htime₀ : t∈Icc t₀ T := ⟨((hl i).1.trans_le ht.1).le,htime.2.le⟩
    have htime₁ : t∈Ioc 0 T := ⟨htime.1,htime.2.le⟩
    have hx := hXt i t ht
    have hxβ := hx.trans_lt hδβ
    obtain ⟨w,HW,Hcurv⟩ := HCq r hr hRR t htime₁
    have hWP := HwP i t htime (hxβ.trans_le hβP)
    have heqp : wP i t=w (X i t) :=
      (HW _ (hxβ.le.trans hβC)).2.2 _ (by
        rw [mem_closedBall,dist_eq_norm]; exact hWP.2.1.trans hεPR) hWP.1
    obtain ⟨v,HV,_⟩ := Hsmall_q r hr hRR t htime₁
    have hv := HV (X i t) (hx.trans hδSmall)
    have hSame : v (X i t)=w (X i t) :=
      (HW _ (hxβ.le.trans hβC)).2.2 _ (closedBall_subset_closedBall hdSRef hv.1) hv.2.1
    have hSmallWP : wP i t∈closedBall mellinBaseUpperSaddle dSmall := by
      rw [heqp,← hSame]; exact hv.1
    have Hax := Hcenter t htime₁
    have hAX : |xStar t|<ηC := (Hax.2.1.trans hεXδ).trans_lt (by
      have H : δ<ηC := hδβ.trans_le hβC
      linarith only [H,hδ])
    have HaxR : ((y t:ℝ):ℂ)*Complex.I∈closedBall mellinBaseUpperSaddle R := by
      rw [mem_closedBall,axial_distance_center]
      exact (abs_le.mpr ⟨by linarith only [Hax.1.1],by linarith only [Hax.1.2]⟩).trans
        (hdεX.trans hεXR)
    have HaxEq := (HW (xStar t) hAX.le).2.2 _ HaxR Hax.2.2
    let H (x : ℝ) := (mellinPerturbedPhase q t x (w x)).re
    have Hzero : deriv H (xStar t)=0 := by
      rw [(Hcurv _ hAX).1.deriv,← HaxEq]
      simp [Complex.mul_re]
    obtain ⟨S,HS⟩ := exists_mellinNearModeIndexFinset ha t β
    have hns : n i∈S := (HS _).mpr ⟨hn i,hxβ⟩
    let Xm (m : ℕ) := mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t
    let wm (m : ℕ) := w (Xm m)
    let g (m : ℕ) := maskedNearThetaMode (Finset.range (q+1)) q a m t β
    have hAbs : ∀ j∈S.erase (n i),
        |g j|≤C*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t (Xm j) (wm j)‖ := by
      intro j hj
      obtain ⟨hj0,hjx⟩ := (HS j).mp (Finset.mem_erase.mp hj).2
      have hjU : |Xm j|<dU := hjx.trans_le hβU
      have hW := HW (Xm j) (hjx.le.trans hβC)
      have H := HUq r hr hRR t htime₁ j hj0 hjU (wm j) hW.1 hW.2.1
      unfold g
      rw [mode_cutoffs_agree_inside hj0 hjx hjU]
      exact H
    have hRelative : ∀ j∈S.erase (n i),
        (mellinPerturbedPhase q t (Xm j) (wm j)).re-(mellinPerturbedPhase q t (Xm (n i)) (wm (n i))).re
          ≤-K*(((j:ℝ)-(n i:ℝ))/(n i:ℝ))^2 := by
      intro j hj
      obtain ⟨hj0,hjx⟩ := (HS j).mp (Finset.mem_erase.mp hj).2
      have hRatio : (j:ℝ)/(n i:ℝ)≤4/3 := by
        have hjR : 0<(j:ℝ) := by exact_mod_cast hj0
        have hnR : 0<(n i:ℝ) := by exact_mod_cast hn i
        have H := mellinModePhaseCoordinate_sub_mode ha hj0 (hn i) t
        change Xm j-X i t=2*Real.log ((j:ℝ)/(n i:ℝ)) at H
        exact (Real.log_le_log_iff (div_pos hjR hnR) (by norm_num)).mp
          (by linarith only [H,(abs_lt.mp hjx).2,(abs_lt.mp hxβ).1,hβLog])
      exact mellin_neighbor_envelope_penalty (H:=H) (l:= -ηC) (u:=ηC)
        ha hj0 (hn i) (Finset.mem_erase.mp hj).1 hRatio hA hB (abs_lt.mp hAX) Hzero
        (fun s hs => (Hcurv s (abs_lt.mpr hs)).1.differentiableAt)
        (fun s hs => ⟨_,(Hcurv s (abs_lt.mpr hs)).2⟩)
        (abs_lt.mp (hxβ.trans_le hβC)) (abs_lt.mp (hjx.trans_le hβC)) (Hwin i ht)
    have hμ : μ₀≤K*(a:ℝ)/(n i:ℝ)^2 := by
      have hnR : 0<(n i:ℝ) := by exact_mod_cast hn i
      have haR : 0<(a:ℝ) := by exact_mod_cast ha
      have J := pow_le_pow_left₀ hnR.le (hBand i).2 2
      rw [mul_pow,Real.sq_sqrt haR.le] at J
      have J' := pow_le_pow_left₀ hη.le hηK 2
      rw [Real.sq_sqrt (div_nonneg hK.le hμ₀.le)] at J'
      have JJ : μ₀*η^2≤K := by
        simpa only [mul_comm] using (le_div_iff₀ hμ₀).mp J'
      refine (le_div_iff₀ (by positivity)).mpr ?_
      nlinarith only [mul_le_mul_of_nonneg_left J hμ₀.le,
        mul_le_mul_of_nonneg_right JJ haR.le]
    have Hsq := Hsum _ hμ S (n i)
    have H_near := abs_actual_near_neighbors_sum_le (q:=q) (t:=t) (w:=wm) (g:=g) hC.le hK
      (hn i) hAbs hRelative Hsq
    have eq_main : wm (n i)=wP i t := heqp.symm
    rw [eq_main] at H_near
    have hRem := HRq r hr hRR t htime₀ S HS (X i t) (hx.trans hδR) (wP i t)
      (closedBall_subset_closedBall hdSR hSmallWP)
    have hResid := HNq r hr hRR t htime₁ (n i) (hn i) (hx.trans hδN) (wP i t)
      (closedBall_subset_closedBall hdSN hSmallWP) hWP.1
    have hNorm : 0<‖mellinSaddleFactor q t (X i t) (wP i t)‖ := by
      exact Hnorm r hr hRR t htime₁ (X i t) (wP i t)
    have hContrib : (∑ j∈S.erase (n i), |g j|)≤Amp i t/8 := by
      refine H_near.trans_eq ?_
      unfold εSum εRem Amp mellinPrincipalRealAmplitude G
      field_simp [hC.ne',Real.pi_ne_zero]
    have hRem' : |criticalFamily (2*q) q a t-(∑ j∈S, g j)|≤Amp i t/8 := by
      refine hRem.trans_eq ?_
      unfold εRem Amp mellinPrincipalRealAmplitude G
      ring
    exact criticalFamily_cosine_error_lt_one_from_components hns ha hNorm hResid hContrib hRem'
  have Hcont (i : Fin m) : ContinuousOn (criticalFamily (2*q) q a) (Icc (l i) (u i)) :=
    fun t ht => (analyticAt_criticalFamily hRR (by omega) (by omega) a (hTime i t ht).1).continuousAt.continuousWithinAt
  have Hθc (i : Fin m) : ContinuousOn (θ i) (Icc (l i) (u i)) :=
    fun t ht => (Hθ i t ht).choose_spec.1.continuousAt.continuousWithinAt
  have Hθgap (i : Fin m) {s t : ℝ} (hs : s∈Icc (l i) (u i)) (ht : t∈Icc (l i) (u i))
      (hst : s<t) : 2*(a:ℝ)*(t-s)≤θ i t-θ i s :=
    real_diff_ge_of_deriv_ge hst (fun v hv => Hθ i v ⟨hs.1.trans hv.1,hv.2.trans ht.2⟩)
  have Hθm (i : Fin m) : StrictMonoOn (θ i) (Icc (l i) (u i)) := by
    intro s hs t ht hst
    have H := Hθgap i hs ht hst
    have haR : 0<(a:ℝ) := by exact_mod_cast ha
    linarith only [H,mul_pos (show 0<2*(a:ℝ) by positivity) (sub_pos.mpr hst)]
  have HDisj : Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)) := by
    intro i j hij
    have Hn : n i≠n j := by
      intro H
      apply hij
      apply Fin.ext
      dsimp [n] at H
      omega
    have H : Disjoint (mellinModeWindow a (n i) xStar) (mellinModeWindow a (n j) xStar) := by
      rcases lt_or_gt_of_ne Hn with h|h
      · exact mellinModeWindow_disjoint ha (hn i) h xStar
      · exact (mellinModeWindow_disjoint ha (hn j) h xStar).symm
    exact H.mono (Ioo_subset_Icc_self.trans (Hwin i)) (Ioo_subset_Icc_self.trans (Hwin j))
  have Hgap (i : Fin m) : 2*(a:ℝ)*(1/(n i:ℝ))/5≤θ i (u i)-θ i (l i) := by
    have H := Hθgap i (left_mem_Icc.mpr (hlu i).le) (right_mem_Icc.mpr (hlu i).le) (hlu i)
    have H' := mul_le_mul_of_nonneg_left (Hlen i) (show 0≤2*(a:ℝ) by positivity)
    exact (show 2*(a:ℝ)*(1/(n i:ℝ))/5≤2*(a:ℝ)*(u i-l i) by
      convert H' using 1 <;> ring).trans H
  exact not_reverseSignRegular_of_phase_windows (m:=2*q) (q:=q) (r:=r) (a:=a)
    (by omega) (by dsimp [r,limitTwoWindow,a,criticalWindowRadius]; omega) l u (fun i => 1/(n i:ℝ)) θ Amp
    (fun i => ht₀.le.trans (hl i).1.le) (fun i => (hlu i).le)
    HDisj Hcont Hθc Hθm (fun i t ht => (hh i t ht).1) (fun i t ht => (hh i t ht).2)
    (fun _ => by positivity) hHarm (by simpa using hcard) Hgap hRR

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_not_reverseSignRegular_theta_critical_window
