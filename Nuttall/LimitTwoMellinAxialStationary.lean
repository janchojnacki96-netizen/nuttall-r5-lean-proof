import Nuttall.LimitTwoMellinLocalTaylor

/-! The moving real parameter for which the genuine saddle lies on
the imaginary axis. The first step of (11.2) needs only one real
monotone equation, not a joint complex implicit-function theorem. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

theorem mellinPerturbedPhaseZ_x_shift (q : ℕ) (t x : ℝ) (z : ℂ) :
    mellinPerturbedPhaseZ q t x z=mellinPerturbedPhaseZ q t 0 z+(x:ℂ)/4 := by
  unfold mellinPerturbedPhaseZ mellinBasePhaseZ
  simp only [Complex.ofReal_zero,zero_div,add_zero]
  ring

theorem mellinAxial_hasDerivAt {q : ℕ} {t c y : ℝ} (hc : 0<c)
    (ha : 0<(criticalWindowRadius q:ℝ)) (hy : c≤|y|)
    (H : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im|≤(criticalWindowRadius q:ℝ)*c/4) :
    HasDerivAt (fun v : ℝ => mellinPerturbedPhaseZ q t 0 ((v:ℂ)*Complex.I))
      (iteratedDeriv 2 (mellinPerturbedPhase q t 0) ((y:ℂ)*Complex.I)*Complex.I) y := by
  let z := (y:ℂ)*Complex.I
  let F := mellinPerturbedPhase q t 0
  have hZ : c≤|z.im| := by simpa [z,Complex.mul_im] using hy
  have HF := analyticAt_mellinPerturbedPhase_of_margin (x:=0) hc ha hZ H
  have hN : ∀ᶠ v in 𝓝 z, c/2 ≤ |v.im| := by
    apply (continuous_abs.comp Complex.continuous_im).continuousAt.eventually
    exact Ici_mem_nhds ((half_lt_self hc).trans_le hZ)
  have HH : (fun v => deriv F v) =ᶠ[𝓝 z] mellinPerturbedPhaseZ q t 0 := by
    filter_upwards [hN] with v hv
    exact (hasDerivAt_mellinPerturbedPhase (half_pos hc) ha hv
      (by simpa only [show (criticalWindowRadius q:ℝ)*(c/2)/2=(criticalWindowRadius q:ℝ)*c/4 by ring] using H)).deriv
  have HD : HasDerivAt (mellinPerturbedPhaseZ q t 0) (iteratedDeriv 2 F z) z := by
    rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
    exact HF.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq HH.symm
  have HC := (HD.comp (y:ℂ) ((hasDerivAt_id (y:ℂ)).mul_const Complex.I)).comp_ofReal
  simpa only [Function.comp_def,id_eq,one_mul,z,F] using HC

theorem mellinAxial_im_hasDerivAt {q : ℕ} {t c y : ℝ} (hc : 0<c)
    (ha : 0<(criticalWindowRadius q:ℝ)) (hy : c≤|y|)
    (H : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im|≤(criticalWindowRadius q:ℝ)*c/4) :
    HasDerivAt (fun v : ℝ => (mellinPerturbedPhaseZ q t 0 ((v:ℂ)*Complex.I)).im)
      ((iteratedDeriv 2 (mellinPerturbedPhase q t 0) ((y:ℂ)*Complex.I)).re) y := by
  have HC := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (mellinAxial_hasDerivAt hc ha hy H)
  convert HC using 1
  · funext v
    rfl
  · change _ = (iteratedDeriv 2 (mellinPerturbedPhase q t 0) ((y:ℂ)*Complex.I)*Complex.I).im
    simp [Complex.mul_im]

theorem real_diff_ge_of_deriv_ge {f : ℝ → ℝ} {C u v : ℝ} (huv : u<v)
    (H : ∀ y∈Icc u v, ∃ d : ℝ, HasDerivAt f d y ∧ C≤d) :
    C*(v-u)≤f v-f u := by
  have HC : ContinuousOn f (Icc u v) := fun y hy =>
    (H y hy).choose_spec.1.continuousAt.continuousWithinAt
  have HD : DifferentiableOn ℝ f (Ioo u v) := fun y hy =>
    (H y (Ioo_subset_Icc_self hy)).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨y,hy,HE⟩ := exists_deriv_eq_slope f huv HC HD
  obtain ⟨d,hd,hCd⟩ := H y (Ioo_subset_Icc_self hy)
  rw [hd.deriv] at HE
  exact (le_div_iff₀ (sub_pos.mpr huv)).mp (HE ▸ hCd)

theorem axial_distance_center (y : ℝ) :
    dist ((y:ℂ)*Complex.I) mellinBaseUpperSaddle=|y-mellinSaddleHeight| := by
  rw [dist_eq_norm]
  have E : (y:ℂ)*Complex.I-mellinBaseUpperSaddle=
    ((y-mellinSaddleHeight:ℝ):ℂ)*Complex.I := by
    unfold mellinBaseUpperSaddle
    push_cast
    ring
  rw [E,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- In a small fixed axial interval there is exactly one height
where the imaginary part of the true stationary equation vanishes.
The real parameter making the entire equation zero is uniformly
as small as desired. No additional integration or common threshold
is substituted for the physical RR level. -/
theorem eventually_mellinAxial_stationary_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ d > (0:ℝ), d≤ε ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ t∈Ioc (0:ℝ) T,
        ∃ y∈Icc (mellinSaddleHeight-d) (mellinSaddleHeight+d),
        ∃ x : ℝ, |x|≤ε ∧ mellinPerturbedPhaseZ q t x ((y:ℂ)*Complex.I)=0 ∧
          ∀ v∈Icc (mellinSaddleHeight-d) (mellinSaddleHeight+d), ∀ s : ℝ,
            mellinPerturbedPhaseZ q t s ((v:ℂ)*Complex.I)=0 → v=y ∧ s=x := by
  obtain ⟨R,κ,M,hR,hκ,hM,HB⟩ := eventually_mellinPerturbedPhase_curvature_and_third_of_RR T
  let c := mellinSaddleHeight/2
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hZ : mellinBaseUpperSaddle.im≠0 := by rw [mellinBaseUpperSaddle_im]; exact mellinSaddleHeight_pos.ne'
  have hCont : ContinuousAt (fun z : ℂ => ‖mellinBasePhaseZ z 0‖) mellinBaseUpperSaddle :=
    (mellinBasePhaseZ_hasDerivAt hZ 0).continuousAt.norm
  have hN : {z : ℂ | ‖mellinBasePhaseZ z 0‖<ε/8}∈𝓝 mellinBaseUpperSaddle :=
    hCont.eventually (Iio_mem_nhds (by
      change ‖mellinBasePhaseZ mellinBaseUpperSaddle 0‖<ε/8
      rw [mellinBasePhaseZ_at_upperSaddle,norm_zero]
      positivity))
  obtain ⟨e,he,HE⟩ := Metric.mem_nhds_iff.mp hN
  let d := min ε (min R (min (e/2) (c/2)))
  have hd : 0<d := lt_min hε (lt_min hR (lt_min (half_pos he) (half_pos hc)))
  have hdε : d≤ε := min_le_left ..
  have hdR : d≤R := (min_le_right ..).trans (min_le_left ..)
  have hde : d≤e/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hdc : d≤c/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨D,hD,HD⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 0
  let α := min (ε/(8*D)) (κ*d/(2*D))
  have hα : 0<α := lt_min (by positivity) (by positivity)
  refine ⟨d,hd,hdε,?_⟩
  filter_upwards [HB,HD,eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,
    eventually_thetaJacobiRootMass_le_of_RR T α hα,eventually_criticalFloor_bounds]
    with q HBq HDq HSq HMq HF r hr hRR t ht
  let Y := mellinSaddleHeight
  let lo := Y-d
  let hi := Y+d
  let a := criticalWindowRadius q
  let B (y : ℝ) := mellinPerturbedPhaseZ q t 0 ((y:ℂ)*Complex.I)
  let f (y : ℝ) := (B y).im
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from
    zero_lt_one.trans_le HF.2.2.1)
  have hS := HSq r hr hRR t ht
  have hM := HMq r hr hRR t ht
  have Hgeo (y : ℝ) (hy : y∈Icc lo hi) : c≤|y| ∧ |y-Y|≤d := by
    refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩
    · have H : Y=2*c := by unfold Y c; ring
      linarith only [H,hy.1,le_abs_self y,hdc,hc]
    · linarith only [hy.1]
    · linarith only [hy.2]
  have hh (y : ℝ) (hy : y∈Icc lo hi) : ∃ u : ℝ, HasDerivAt f u y ∧ κ≤u := by
    have Hder := mellinAxial_im_hasDerivAt (q:=q) (t:=t) hc ha (Hgeo y hy).1 hS
    refine ⟨_,Hder,?_⟩
    apply (HBq r hr hRR t ht 0 _ ?_).1
    rw [mem_closedBall,axial_distance_center]
    exact (Hgeo y hy).2.trans hdR
  have hSep (y z : ℝ) (hy : y∈Icc lo hi) (hz : z∈Icc lo hi) (hyz : y<z) :
      κ*(z-y)≤f z-f y :=
    real_diff_ge_of_deriv_ge hyz (fun v hv => hh v ⟨hy.1.trans hv.1,hv.2.trans hz.2⟩)
  have hLC (y : ℝ) (hy : y∈Icc lo hi) :
      ‖B y-mellinBasePhaseZ ((y:ℂ)*Complex.I) 0‖≤D*α := by
    unfold B mellinPerturbedPhaseZ
    rw [add_sub_cancel_left,norm_div,Complex.norm_natCast,div_le_iff₀ ha]
    have hzI : c≤|((y:ℂ)*Complex.I).im| := by simpa using (Hgeo y hy).1
    have J := (HDq r hr hRR t ht _ hzI).2
    rw [zero_add,iteratedDeriv_one] at J
    exact J.trans ((mul_le_mul_of_nonneg_left hM hD.le).trans_eq (by ring))
  have hα₁ : D*α≤ε/8 := by
    have H := mul_le_mul_of_nonneg_left (min_le_left (ε/(8*D)) (κ*d/(2*D))) hD.le
    convert H using 1
    field_simp
  have hα₂ : D*α≤κ*d/2 := by
    have H := mul_le_mul_of_nonneg_left (min_le_right (ε/(8*D)) (κ*d/(2*D))) hD.le
    convert H using 1
    field_simp
  have hYlo : lo<Y := by unfold lo; linarith only [hd]
  have hYhi : Y<hi := by unfold hi; linarith only [hd]
  have hlo := left_mem_Icc.mpr (hYlo.le.trans hYhi.le)
  have hhi := right_mem_Icc.mpr (hYlo.le.trans hYhi.le)
  have hY : Y∈Icc lo hi := ⟨hYlo.le,hYhi.le⟩
  have hCY := (hLC Y hY).trans hα₂
  have hYn : ‖B Y‖≤κ*d/2 := by
    change ‖B Y-mellinBasePhaseZ mellinBaseUpperSaddle 0‖≤_ at hCY
    rwa [mellinBasePhaseZ_at_upperSaddle,sub_zero] at hCY
  have hYi : |f Y|≤κ*d/2 := (Complex.abs_im_le_norm _).trans hYn
  have hLeft : f lo≤0 := by
    have H := hSep lo Y hlo hY hYlo
    change κ*(Y-(Y-d))≤f Y-f lo at H
    linarith only [H,(abs_le.mp hYi).2,mul_pos hκ hd]
  have hRight : 0≤f hi := by
    have H := hSep Y hi hY hhi hYhi
    change κ*(Y+d-Y)≤f hi-f Y at H
    linarith only [H,(abs_le.mp hYi).1,mul_pos hκ hd]
  have hFC : ContinuousOn f (Icc lo hi) := fun y hy =>
    (hh y hy).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hzero⟩ := (intermediate_value_Icc (hYlo.le.trans hYhi.le) hFC) ⟨hLeft,hRight⟩
  let x := -4*(B y).re
  have hBy : ‖B y‖≤ε/4 := by
    have HC : ((y:ℂ)*Complex.I)∈ball mellinBaseUpperSaddle e := by
      rw [mem_ball,axial_distance_center]
      linarith only [(Hgeo y hy).2,hde,he]
    have J : ‖mellinBasePhaseZ ((y:ℂ)*Complex.I) 0‖<ε/8 := HE HC
    have G := (hLC y hy).trans hα₁
    have HH := norm_sub_le_norm_sub_add_norm_sub (B y) (mellinBasePhaseZ ((y:ℂ)*Complex.I) 0) 0
    simp only [sub_zero] at HH
    exact HH.trans (by linarith only [J,G])
  have hx : |x|≤ε := by
    unfold x
    rw [abs_mul,abs_neg,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
    linarith only [(Complex.abs_re_le_norm (B y)).trans hBy]
  have re_shift (s : ℝ) : (((s:ℂ)/4).re)=s/4 := by
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.ofReal_re]
  have im_shift (s : ℝ) : (((s:ℂ)/4).im)=0 := by
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.ofReal_im,zero_div]
  have Hcrit : mellinPerturbedPhaseZ q t x ((y:ℂ)*Complex.I)=0 := by
    rw [mellinPerturbedPhaseZ_x_shift]
    change B y+(x:ℂ)/4=0
    apply Complex.ext
    · rw [Complex.add_re,re_shift,Complex.zero_re]
      unfold x
      ring
    · rw [Complex.add_im,im_shift,add_zero,Complex.zero_im]
      exact hzero
  refine ⟨y,hy,x,hx,Hcrit,?_⟩
  intro v hv s Hs
  rw [mellinPerturbedPhaseZ_x_shift] at Hs
  have h0v : f v=0 := by
    have J := congrArg Complex.im Hs
    rw [Complex.add_im,im_shift,add_zero,Complex.zero_im] at J
    exact J
  have hv' : v=y := by
    rcases lt_trichotomy v y with hvy|rfl|hyv
    · have J := hSep v y hv hy hvy
      rw [h0v,hzero,sub_self] at J
      exact False.elim ((not_lt_of_ge J) (mul_pos hκ (sub_pos.mpr hvy)))
    · rfl
    · have J := hSep y v hy hv hyv
      rw [h0v,hzero,sub_self] at J
      exact False.elim ((not_lt_of_ge J) (mul_pos hκ (sub_pos.mpr hyv)))
  refine ⟨hv',?_⟩
  rw [hv'] at Hs
  have J := congrArg Complex.re Hs
  rw [Complex.add_re,re_shift,Complex.zero_re] at J
  unfold x B
  linarith only [J]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinAxial_stationary_of_RR
