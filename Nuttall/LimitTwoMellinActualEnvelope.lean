import Nuttall.LimitTwoMellinLocalEnvelope
import Nuttall.LimitTwoMellinMovingCenter

/-! The physical saddle branch gives an actual strictly concave
real envelope on a common small x interval. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

private theorem mellinPerturbedPhase_x_split (q : ℕ) (t x : ℝ) (z : ℂ) :
    mellinPerturbedPhase q t x z=mellinPerturbedPhase q t 0 z+(x:ℂ)*z/4 := by
  unfold mellinPerturbedPhase mellinBasePhase
  simp only [Complex.ofReal_zero,add_zero,mul_one]
  ring

private theorem second_phase_deriv_eq {P : ℂ → ℂ} :
    iteratedDeriv 2 P = deriv (deriv P) := by
  rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]

private theorem ofReal_disk_im {z : ℂ}
    (hz : z∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4)) :
    mellinSaddleHeight/2≤|z.im| := by
  have H : |z.im-mellinSaddleHeight|≤mellinSaddleHeight/4 := by
    rw [← mellinBaseUpperSaddle_im,← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm,mellinBaseUpperSaddle_im]; exact hz)
  linarith only [(abs_le.mp H).1,le_abs_self z.im,mellinSaddleHeight_pos]

/-- The implicit branch used below is the same unique true stationary
point already built by contraction, not a nominal formal saddle. -/
theorem eventually_mellinActualEnvelope_strict_concavity_with_margin_of_RR (T d₀ : ℝ) (hd₀ : 0<d₀) :
    ∃ η R : ℝ, 0<η ∧ 0<R ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ t∈Ioc (0:ℝ) T,
        ∃ w : ℝ → ℂ,
          (∀ x : ℝ, |x|≤η →
            w x∈closedBall mellinBaseUpperSaddle d₀ ∧ mellinPerturbedPhaseZ q t x (w x)=0 ∧
              ∀ z∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x z=0 → z=w x) ∧
          (∀ x : ℝ, |x|<η →
            let H (v : ℝ) := (mellinPerturbedPhase q t v (w v)).re
            let J := (iteratedDeriv 2 (mellinPerturbedPhase q t 0)) (w x)
            HasDerivAt H ((w x).re/4) x ∧
            HasDerivAt (deriv H) (((-(4:ℂ)*J)⁻¹).re/4) x ∧
              ((-(4:ℂ)*J)⁻¹).re/4<0) := by
  obtain ⟨R,e,D,hR,he,hD,HA⟩ := eventually_mellinActualUpperSaddle_existsUnique_of_RR T
  obtain ⟨R',κ,M,hR',hκ,hM,HB⟩ := eventually_mellinPerturbedPhase_curvature_and_third_of_RR T
  let c := mellinSaddleHeight/2
  let d := min d₀ (min (R/2) (min (R'/2) (mellinSaddleHeight/8)))
  let η := min e (d/(4*D))
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hd : 0<d := lt_min hd₀ (lt_min (half_pos hR) (lt_min (half_pos hR') (by positivity [mellinSaddleHeight_pos])))
  have hη : 0<η := lt_min he (by positivity)
  have hηe : η≤e := min_le_left ..
  have hηD : η≤d/(4*D) := min_le_right ..
  have hd_d₀ : d≤d₀ := min_le_left ..
  have hdR : d≤R/2 := (min_le_right ..).trans (min_le_left ..)
  have hdR' : d≤R'/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hdc : d≤mellinSaddleHeight/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨η,R,hη,hR,?_⟩
  filter_upwards [HA,HB,eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,
    eventually_thetaJacobiRootMass_le_of_RR T (d/(4*D)) (by positivity),eventually_criticalFloor_bounds]
    with q HAq HBq HS HM HF r hr hRR t ht
  let a := criticalWindowRadius q
  let P := mellinPerturbedPhase q t 0
  have hA : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have HStrip := HS r hr hRR t ht
  have HMass := HM r hr hRR t ht
  have hMass : thetaJacobiRootMass q t/(a:ℝ)≤d/(4*D) := (div_le_iff₀ hA).mpr HMass
  let I := Icc (-η) η
  have Hany (x : I) : ∃ z∈closedBall mellinBaseUpperSaddle (d/2),
      mellinPerturbedPhaseZ q t x z=0 ∧
        ∀ y∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x y=0 → y=z := by
    have hx : |(x:ℝ)|≤η := abs_le.mpr x.2
    obtain ⟨z,_,HZ,HDz,HU⟩ := HAq r hr hRR t ht x (hx.trans hηe)
    refine ⟨z,?_,HZ,HU⟩
    rw [mem_closedBall,dist_eq_norm]
    apply HDz.trans
    have HH := mul_le_mul_of_nonneg_left (add_le_add (hx.trans hηD) hMass) hD.le
    refine HH.trans_eq ?_
    field_simp
    norm_num
  choose v Hv using Hany
  let w (x : ℝ) : ℂ := if h : x∈I then v ⟨x,h⟩ else mellinBaseUpperSaddle
  have hData (x : ℝ) (hx : x∈I) : w x∈closedBall mellinBaseUpperSaddle (d/2) ∧
      mellinPerturbedPhaseZ q t x (w x)=0 ∧
      ∀ y∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x y=0 → y=w x := by
    simpa [w,hx] using Hv ⟨x,hx⟩
  have hAnalytic (z : ℂ) (hz : z∈closedBall mellinBaseUpperSaddle (d/2)) : AnalyticAt ℂ P z :=
    analyticAt_mellinPerturbedPhase_of_margin hc hA
      (ofReal_disk_im (closedBall_subset_closedBall
        (by linarith only [hdc,mellinSaddleHeight_pos]) hz)) HStrip
  have hDer (z : ℂ) (hz : c≤|z.im|) : deriv P z=mellinPerturbedPhaseZ q t 0 z :=
    (hasDerivAt_mellinPerturbedPhase hc hA hz (fun ρ hρ =>
      (HStrip ρ hρ).trans (by linarith only [mul_pos hA hc]))).deriv
  refine ⟨w,?_,?_⟩
  · intro x hx
    have H := hData x (abs_le.mp hx)
    exact ⟨closedBall_subset_closedBall (by linarith only [hd_d₀,hd]) H.1,H.2⟩
  intro x hx H J
  have hxI : x∈I := abs_le.mp hx.le
  have hW := (hData x hxI).1
  have hS := (hData x hxI).2.1
  have hJ : κ≤J.re :=
    (HBq r hr hRR t ht 0 (w x) (closedBall_subset_closedBall
      (by linarith only [hdR',hR']) hW)).1
  have hJ₀ : J≠0 := fun e => by
    rw [e,Complex.zero_re] at hJ
    exact hκ.not_ge hJ
  have hzIm : c≤|(w x).im| :=
    ofReal_disk_im (closedBall_subset_closedBall (by linarith only [hdc,mellinSaddleHeight_pos]) hW)
  have hPS : deriv P (w x)+(x:ℂ)/4=0 := by
    rw [hDer (w x) hzIm,← mellinPerturbedPhaseZ_x_shift]
    exact hS
  obtain ⟨W,hWx,hWS,hWD,hWF,hWH⟩ := mellinStationaryEnvelope_local
    (hAnalytic (w x) hW) hPS (by rwa [← second_phase_deriv_eq])
  let F (v : ℝ) := P (W v)+(v:ℂ)*W v/4
  have hWN : ∀ᶠ v in 𝓝 x, W v∈ball mellinBaseUpperSaddle (2*d) := by
    have HH : w x∈ball mellinBaseUpperSaddle (2*d) := by
      apply closedBall_subset_ball _ hW
      linarith only [hd]
    exact (hWD.continuousAt.tendsto).eventually (hWx.symm ▸ isOpen_ball.mem_nhds HH)
  have hxN : ∀ᶠ v in 𝓝 x, v∈I := Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
  have hEq : W =ᶠ[𝓝 x] w := by
    filter_upwards [hWN,hxN,hWS] with u hu huI H
    have huR : W u∈closedBall mellinBaseUpperSaddle R :=
      closedBall_subset_closedBall (by linarith only [hdR]) (ball_subset_closedBall hu)
    have huC : W u∈closedBall mellinBaseUpperSaddle (mellinSaddleHeight/4) :=
      closedBall_subset_closedBall (by linarith only [hdc]) (ball_subset_closedBall hu)
    have H' := H
    rw [hDer (W u) (ofReal_disk_im huC),← mellinPerturbedPhaseZ_x_shift] at H'
    exact (hData u huI).2.2 (W u) huR H'
  have hFE : (fun u => (F u).re) =ᶠ[𝓝 x] H := by
    filter_upwards [hEq] with u hu
    unfold F H
    rw [hu]
    exact congrArg Complex.re (mellinPerturbedPhase_x_split q t u (w u)).symm
  have hHfirst := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hWF
  have hHfirst' : HasDerivAt (fun u => (F u).re) ((w x).re/4) x := by
    convert hHfirst using 1
    · funext u
      rfl
    · change _=(w x/4).re
      rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
  have hJform : ((-(4:ℂ)*J)⁻¹).re/4<0 := by
    rw [Complex.inv_re]
    apply div_neg_of_neg_of_pos _ (by norm_num)
    apply div_neg_of_neg_of_pos
    · rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re]
      simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_neg_of_neg_of_pos (by norm_num) (hκ.trans_le hJ)
    · rw [Complex.normSq_pos]
      exact mul_ne_zero (by norm_num) hJ₀
  refine ⟨hHfirst'.congr_of_eventuallyEq hFE.symm,?_,hJform⟩
  have JJ : J=deriv (deriv P) (w x) := congrFun second_phase_deriv_eq (w x)
  rw [JJ]
  exact hWH.congr_of_eventuallyEq hFE.deriv.symm

theorem eventually_mellinActualEnvelope_strict_concavity_of_RR (T : ℝ) :
    ∃ η R : ℝ, 0<η ∧ 0<R ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ t∈Ioc (0:ℝ) T,
        ∃ w : ℝ → ℂ,
          (∀ x : ℝ, |x|≤η →
            mellinPerturbedPhaseZ q t x (w x)=0 ∧
              ∀ z∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x z=0 → z=w x) ∧
          (∀ x : ℝ, |x|<η →
            let H (v : ℝ) := (mellinPerturbedPhase q t v (w v)).re
            let J := (iteratedDeriv 2 (mellinPerturbedPhase q t 0)) (w x)
            HasDerivAt H ((w x).re/4) x ∧
            HasDerivAt (deriv H) (((-(4:ℂ)*J)⁻¹).re/4) x ∧
              ((-(4:ℂ)*J)⁻¹).re/4<0) := by
  obtain ⟨η,R,hη,hR,H⟩ := eventually_mellinActualEnvelope_strict_concavity_with_margin_of_RR T 1 zero_lt_one
  refine ⟨η,R,hη,hR,?_⟩
  filter_upwards [H] with q HQ r hr hRR t ht
  obtain ⟨w,Hw,H⟩ := HQ r hr hRR t ht
  exact ⟨w,fun x hx => (Hw x hx).2,H⟩

/-- The true moving axial point is the unique maximum of the physical
real envelope near the saddle. Its Lipschitz rate is uniform in time,
sound also for arbitrarily small time differences, and tends to
zero as the critical rank grows. -/
theorem eventually_mellinActualEnvelope_unique_maximum_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η C : ℝ, 0<η ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∃ xStar : ℝ → ℝ,
          (∀ t∈Ioc (0:ℝ) T, |xStar t|≤ε ∧ |xStar t|<η ∧
            ∃ w : ℝ → ℂ,
              (∀ x : ℝ, |x|≤η → mellinPerturbedPhaseZ q t x (w x)=0) ∧
              (w (xStar t)).re=0 ∧
              ∀ x : ℝ, |x|<η → x≠xStar t →
                (mellinPerturbedPhase q t x (w x)).re <
                (mellinPerturbedPhase q t (xStar t) (w (xStar t))).re) ∧
          ∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T,
            |xStar t-xStar s|≤C/Real.log q*|t-s| := by
  obtain ⟨η,R,hη,hR,HE⟩ := eventually_mellinActualEnvelope_strict_concavity_of_RR T
  let ε₀ := min ε (min (η/2) R)
  have hε₀ : 0<ε₀ := lt_min hε (lt_min (half_pos hη) hR)
  obtain ⟨d,C,hd,hdε₀,hC,HM⟩ := eventually_mellinAxial_moving_center_of_RR T ε₀ hε₀
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [HE,HM] with q HEq HMq r hr hRR
  obtain ⟨y,xStar,Hcenter,Htime⟩ := HMq r hr hRR
  refine ⟨xStar,?_,fun s hs t ht => (Htime s hs t ht).2⟩
  intro t ht
  obtain ⟨hy,hx,hStationary⟩ := Hcenter t ht
  have hdR : d≤R := hdε₀.trans ((min_le_right ..).trans (min_le_right ..))
  have hxη : |xStar t|<η :=
    (hx.trans ((min_le_right ..).trans (min_le_left ..))).trans_lt (half_lt_self hη)
  obtain ⟨w,HW,Henv⟩ := HEq r hr hRR t ht
  have Haxis := (HW (xStar t) hxη.le).2 (((y t):ℂ)*Complex.I) (by
    rw [mem_closedBall,axial_distance_center]
    exact (abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩).trans hdR) hStationary
  have Hreal : (w (xStar t)).re=0 := by rw [← Haxis]; simp [Complex.mul_re]
  let H (x : ℝ) := (mellinPerturbedPhase q t x (w x)).re
  let A := Ioo (-η) η
  have hxA : xStar t∈A := abs_lt.mp hxη
  have h₁ (x : ℝ) (hx : x∈A) : HasDerivAt H ((w x).re/4) x :=
    (Henv x (abs_lt.mpr hx)).1
  have h₂ (x : ℝ) (hx : x∈A) : ∃ d : ℝ, HasDerivAt (deriv H) d x ∧ d<0 := by
    have h := (Henv x (abs_lt.mpr hx)).2
    exact ⟨_,h.1,h.2⟩
  have Hanti : StrictAntiOn (deriv H) A := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    · exact fun x hx => (h₂ x hx).choose_spec.1.continuousAt.continuousWithinAt
    · intro x hx
      have H := h₂ x (interior_subset hx)
      rw [H.choose_spec.1.deriv]
      exact H.choose_spec.2
  have Hzero : deriv H (xStar t)=0 := by rw [(h₁ _ hxA).deriv,Hreal,zero_div]
  refine ⟨hx.trans (min_le_left ..),hxη,w,fun x hx => (HW x hx).1,Hreal,?_⟩
  intro x hx hxne
  have hxA' : x∈A := abs_lt.mp hx
  have HK {u v : ℝ} (hu : u∈A) (hv : v∈A) (huv : u<v) :
      ∃ c∈Ioo u v, deriv H c = (H v-H u)/(v-u) := by
    have hSub : Icc u v⊆A := fun x hx => ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩
    exact exists_deriv_eq_slope H huv
      (fun x hx => (h₁ x (hSub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (h₁ x (hSub (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt)
  change H x<H (xStar t)
  rcases lt_or_gt_of_ne hxne with h|h
  · obtain ⟨c,hc,Hc⟩ := HK hxA' hxA h
    have hCA : c∈A := ⟨hxA'.1.trans hc.1,hc.2.trans hxA.2⟩
    have HPos := Hanti hCA hxA hc.2
    rw [Hzero,Hc] at HPos
    linarith only [(div_pos_iff_of_pos_right (sub_pos.mpr h)).mp HPos]
  · obtain ⟨c,hc,Hc⟩ := HK hxA hxA' h
    have hCA : c∈A := ⟨hxA.1.trans hc.1,hc.2.trans hxA'.2⟩
    have Hneg := Hanti hxA hCA hc.1
    rw [Hzero,Hc] at Hneg
    have J := (div_lt_iff₀ (sub_pos.mpr h)).mp Hneg
    linarith only [J]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinActualEnvelope_strict_concavity_of_RR

#print axioms Nuttall.LimitTwo.eventually_mellinActualEnvelope_unique_maximum_of_RR
