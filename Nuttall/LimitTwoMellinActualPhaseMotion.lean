import Nuttall.LimitTwoMellinPhaseMotion

/-! Time derivative of the actual oscillatory exponent, including
the restoration of the canonical base phase. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

noncomputable def mellinRawStationaryPhase (q : ℕ) (t x : ℝ) (z : ℂ) : ℂ :=
  mellinBasePhase z x+thetaMellinCanonicalLog q t z/(criticalWindowRadius q:ℂ)

private theorem phaseCoordinate_affine {a : ℕ} (ha : 0<a) {Z : ℝ} (hZ : 0<Z) (t : ℝ) :
    mellinModePhaseCoordinate a Z t =
      mellinModePhaseCoordinate a Z 0+4*t := by
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  unfold mellinModePhaseCoordinate
  rw [Real.log_div (by positivity) (by positivity [Real.pi_pos]),
    Real.log_div (by positivity) (by positivity [Real.pi_pos]),
    Real.log_mul hZ.ne' (Real.exp_pos _).ne',Real.log_mul hZ.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  ring

private theorem phaseZ_hasDerivAt_of_strip {q : ℕ} {t x c : ℝ} {z : ℂ}
    (hc : 0<c) (ha : 0<(criticalWindowRadius q:ℝ)) (hz : c≤|z.im|)
    (HS : ∀ ρ∈(thetaJacobi q t).charpoly.roots, |ρ.im|≤(criticalWindowRadius q:ℝ)*c/4) :
    HasDerivAt (mellinPerturbedPhaseZ q t x)
      (iteratedDeriv 2 (mellinPerturbedPhase q t x) z) z := by
  let F := mellinPerturbedPhase q t x
  have HF := analyticAt_mellinPerturbedPhase_of_margin (x:=x) hc ha hz HS
  have hN : ∀ᶠ v in 𝓝 z, c/2≤|v.im| :=
    (continuous_abs.comp Complex.continuous_im).continuousAt.eventually
      (Ici_mem_nhds ((half_lt_self hc).trans_le hz))
  have HH : deriv F =ᶠ[𝓝 z] mellinPerturbedPhaseZ q t x := by
    filter_upwards [hN] with v hv
    exact (hasDerivAt_mellinPerturbedPhase (half_pos hc) ha hv
      (by simpa only [show (criticalWindowRadius q:ℝ)*(c/2)/2=(criticalWindowRadius q:ℝ)*c/4 by ring] using HS)).deriv
  rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  exact HF.deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq HH.symm

private theorem hasDerivAt_rawSpectral {q : ℕ} {t x c : ℝ} {z : ℂ}
    (hc : 0<c) (ha : 0<(criticalWindowRadius q:ℝ)) (hz : c≤|z.im|)
    (HS : ∀ ρ∈(thetaJacobi q t).charpoly.roots, |ρ.im|≤(criticalWindowRadius q:ℝ)*c/2) :
    HasDerivAt (mellinRawStationaryPhase q t x) (mellinPerturbedPhaseZ q t x z) z := by
  have HL := hasDerivAt_rootStripLog _ ha hc hz HS
  have HC : DifferentiableAt ℂ (thetaMellinCanonicalLog q t) z := HL.differentiableAt
  have HB := mellinBasePhase_hasDerivAt (abs_pos.mp (hc.trans_le hz)) x
  exact HB.add (HC.hasDerivAt.div_const _)

/-- The actual unwrapped phase derivative, divided by a, differs
from the base height by at most ε + C/log q on a common small
physical near-mode domain. The scalar amplitude of the shrinking
window asymptotic is constant and does not need differentiation. -/
theorem eventually_mellinActualPhase_speed_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η C : ℝ, 0<η ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ Z > (0:ℝ),
        let a := criticalWindowRadius q
        let X := fun t => mellinModePhaseCoordinate a Z t
        ∃ w : ℝ → ℂ, ∀ t∈Ioo (0:ℝ) T, |X t|<η →
          mellinPerturbedPhaseZ q t (X t) (w t)=0 ∧
          ‖w t-mellinBaseUpperSaddle‖≤ε ∧
          ∃ v : ℝ, HasDerivAt (fun s => (mellinRawStationaryPhase q s (X s) (w s)).im) v t ∧
            |v-mellinSaddleHeight|≤ε+C/Real.log q := by
  obtain ⟨R,κ,M,hR,hκ,hM,Hcurv⟩ := eventually_mellinPerturbedPhase_curvature_and_third_of_RR T
  let c := mellinSaddleHeight/2
  let d := min R (min (mellinSaddleHeight/4) ε)
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hd : 0<d := lt_min hR (lt_min (by positivity [mellinSaddleHeight_pos]) hε)
  have hdR : d≤R := min_le_left ..
  have hd₀ : d≤mellinSaddleHeight/4 := (min_le_right ..).trans (min_le_left ..)
  have hdε : d≤ε := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨η,R',hη,hR',Hw⟩ := eventually_mellinActualEnvelope_strict_concavity_with_margin_of_RR T d hd
  obtain ⟨K,hK,HK⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  obtain ⟨D,hD,HD⟩ := eventually_mellinPerturbedPhaseZ_time_lipschitz_of_RR T c hc
  obtain ⟨C,hC,HC⟩ := eventually_thetaMellinSymbol_mixedSlope_le_of_RR T c hc 0
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [Hcurv,Hw,HK,HD,HC,eventually_thetaCanonicalLog_time_hasDerivAt_of_RR T c hc,
    eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,
    eventually_thetaJacobiRootMass_le_of_RR T (1/K) (by positivity),eventually_criticalFloor_bounds]
    with q Hcq Hwq HKq HDq HCq Htime HS HM HF r hr hRR Z hZ a X
  let A := closedBall mellinBaseUpperSaddle d
  let V := {t : ℝ | t∈Ioc (0:ℝ) T ∧ |X t|≤η}
  let U := c⁻¹^2+c⁻¹/4+1
  let L := (D/Real.log (q:ℝ)+1)/κ
  have hA : 0<a := zero_lt_one.trans_le HF.2.2.1
  have ha : 0<(a:ℝ) := by exact_mod_cast hA
  have hLog : 0<Real.log (q:ℝ) := zero_lt_one.trans_le HF.1
  have hU : 0≤U := by unfold U; positivity
  have hL : 0≤L := by unfold L; positivity
  have hGeo (z : ℂ) (hz : z∈A) : c≤|z.im| := by
    have H : |z.im-mellinSaddleHeight|≤d := by
      simpa only [Complex.sub_im,mellinBaseUpperSaddle_im] using
        (Complex.abs_im_le_norm (z-mellinBaseUpperSaddle)).trans (by rwa [← dist_eq_norm])
    unfold c
    linarith only [(abs_le.mp H).1,le_abs_self z.im,hd₀,mellinSaddleHeight_pos]
  have hChoose (t : V) : ∃ z∈A, mellinPerturbedPhaseZ q t (X t) z=0 := by
    obtain ⟨w,Hw,_⟩ := Hwq r hr hRR t t.2.1
    exact ⟨w (X t),(Hw (X t) t.2.2).1,(Hw (X t) t.2.2).2.1⟩
  choose W HW using hChoose
  let w (t : ℝ) : ℂ := if h : t∈V then W ⟨t,h⟩ else mellinBaseUpperSaddle
  have hData (t : ℝ) (ht : t∈V) : w t∈A ∧ mellinPerturbedPhaseZ q t (X t) (w t)=0 := by
    simpa [w,ht] using HW ⟨t,ht⟩
  have hHX (t : ℝ) : X t=X 0+4*t := phaseCoordinate_affine hA hZ t
  have HDer (t x : ℝ) (ht : t∈Ioc (0:ℝ) T) (z : ℂ) (hz : z∈A) :
      HasDerivAt (mellinPerturbedPhaseZ q t x) (iteratedDeriv 2 (mellinPerturbedPhase q t x) z) z :=
    phaseZ_hasDerivAt_of_strip hc ha (hGeo z hz) (HS r hr hRR t ht)
  have HBound (t x : ℝ) (ht : t∈Ioc (0:ℝ) T) (z : ℂ) (hz : z∈A) :
      ‖iteratedDeriv 2 (mellinPerturbedPhase q t x) z‖≤U := by
    have hIm := hGeo z hz
    have hMpos : 0<‖z‖ := hc.trans_le (hIm.trans (Complex.abs_im_le_norm _))
    rw [iteratedDeriv_mellinPerturbedPhase hc ha hIm (HS r hr hRR t ht) (by norm_num : 0<(2:ℕ)),
      iteratedDeriv_mellinBasePhase_two (abs_pos.mp (hc.trans_le hIm))]
    have H := (HKq r hr hRR t ht z hIm).2
    have HLog : ‖iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)‖≤1 := by
      rw [norm_div,Complex.norm_natCast,div_le_iff₀ ha,one_mul]
      have E : K*(1/K*(a:ℝ))=(a:ℝ) := by field_simp
      exact H.trans ((mul_le_mul_of_nonneg_left (HM r hr hRR t ht) hK.le).trans_eq E)
    have HBase : ‖mellinBasePhaseZZ z‖≤c⁻¹^2+c⁻¹/4 := by
      unfold mellinBasePhaseZZ
      apply (norm_sub_le ..).trans
      rw [norm_neg,norm_pow,norm_inv,norm_div,norm_inv,show ‖(4:ℂ)‖=4 by norm_num]
      have Hinv := (inv_le_inv₀ hMpos hc).2 (hIm.trans (Complex.abs_im_le_norm _))
      gcongr
    exact (norm_add_le ..).trans (add_le_add HBase HLog)
  have HLip (s t : ℝ) (hs : s∈V) (ht : t∈V) : ‖w t-w s‖≤L*|t-s| := by
    have Hst := hData s hs
    have Htt := hData t ht
    let B := mellinPerturbedPhaseZ q t (X t)
    have H := norm_image_sub_ge_of_re_deriv_ge (κ:=κ) (convex_closedBall _ _) Hst.1 Htt.1 (F:=B)
      (fun z hz => ⟨(HDer t (X t) ht.1 z hz).differentiableAt,by
        rw [(HDer t (X t) ht.1 z hz).deriv]
        exact (Hcq r hr hRR t ht.1 (X t) z (closedBall_subset_closedBall hdR hz)).1⟩)
    have HE : B (w t)=0 := Htt.2
    rw [HE,zero_sub,norm_neg] at H
    have hXdiff : (X t:ℂ)/4-(X s:ℂ)/4=((t-s:ℝ):ℂ) := by
      rw [hHX t,hHX s]
      push_cast
      ring
    have hShift : B (w s) =
        mellinPerturbedPhaseZ q t 0 (w s)-mellinPerturbedPhaseZ q s 0 (w s)+((t-s:ℝ):ℂ) := by
      have E := Hst.2
      rw [mellinPerturbedPhaseZ_x_shift] at E
      unfold B
      rw [mellinPerturbedPhaseZ_x_shift,← hXdiff]
      linear_combination E
    rw [hShift] at H
    have H' := HDq r hr hRR (w s) (hGeo _ Hst.1) 0 s hs.1 t ht.1
    have HH := H.trans ((norm_add_le ..).trans (add_le_add H' (show ‖((t-s:ℝ):ℂ)‖≤|t-s| by
      rw [Complex.norm_real,Real.norm_eq_abs])))
    have Hrat : ‖w t-w s‖≤((D/Real.log (q:ℝ))*|t-s|+|t-s|)/κ :=
      (le_div_iff₀ hκ).mpr (by simpa only [mul_comm κ] using HH)
    exact Hrat.trans_eq (by unfold L; ring)
  refine ⟨w,?_⟩
  intro t ht hx
  have htV : t∈V := ⟨Ioo_subset_Ioc_self ht,hx.le⟩
  have hDat := hData t htV
  have HWd : dist (w t) mellinBaseUpperSaddle≤d := hDat.1
  have hW : ‖w t-mellinBaseUpperSaddle‖≤ε := by rw [dist_eq_norm] at HWd; exact HWd.trans hdε
  have hN : ∀ᶠ s in 𝓝 t, s∈V := by
    have HxC : Continuous X := by
      have E : X=fun s => X 0+4*s := funext hHX
      rw [E]
      fun_prop
    have HH : ∀ᶠ s in 𝓝 t, s∈Ioo (0:ℝ) T := isOpen_Ioo.mem_nhds ht
    exact (HH.mono Ioo_subset_Ioc_self).and (HxC.continuousAt.abs.eventually (Iic_mem_nhds hx))
  let S (s : ℝ) (z : ℂ) := mellinRawStationaryPhase q s (X s) z
  have hVar := Htime r hr hRR (w t) (hGeo _ hDat.1) t htV.1
  have hX' : HasDerivAt X 4 t := by
    have E : X=fun s => X 0+4*s := funext hHX
    rw [E]
    convert (((hasDerivAt_id t).const_mul (4:ℝ)).const_add (X 0)) using 1 <;> simp
  have hTime0 :
      HasDerivAt (fun s => S s (w t))
        (w t+thetaMellinSymbol_logTimeSlope q t ((a:ℂ)*w t)/(a:ℂ)) t := by
    have HB := (mellinBasePhase_x_hasDerivAt (w t) (X t)).scomp t hX'
    have H := HB.add (hVar.div_const (a:ℂ))
    convert H using 1
    · funext s
      rfl
    · simp [Complex.real_smul]
      ring
  have hWlip : ∀ᶠ s in 𝓝 t, ‖w s-w t‖≤L*|s-t| := hN.mono fun s hs => HLip t s htV hs
  have hQuad : ∀ᶠ s in 𝓝 t, ‖S s (w s)-S s (w t)‖≤U*‖w s-w t‖^2 := by
    filter_upwards [hN] with s hs
    have Hss := hData s hs
    have HSraw (z : ℂ) (hz : z∈A) : HasDerivAt (S s)
        (mellinPerturbedPhaseZ q s (X s) z) z :=
      hasDerivAt_rawSpectral hc ha (hGeo z hz)
        (fun ρ hρ => (HS r hr hRR s hs.1 ρ hρ).trans (by linarith only [mul_pos ha hc]))
    have HEq (z : ℂ) (hz : z∈A) : deriv (S s) z=mellinPerturbedPhaseZ q s (X s) z :=
      (HSraw z hz).deriv
    have H₂ (z : ℂ) (hz : z∈A) : DifferentiableAt ℂ (deriv (S s)) z ∧ ‖deriv (deriv (S s)) z‖≤U := by
      have hIm := hGeo z hz
      have HN : ∀ᶠ v in 𝓝 z, c/2≤|v.im| :=
        (continuous_abs.comp Complex.continuous_im).continuousAt.eventually
          (Ici_mem_nhds ((half_lt_self hc).trans_le hIm))
      have HH : mellinPerturbedPhaseZ q s (X s) =ᶠ[𝓝 z] deriv (S s) := by
        filter_upwards [HN] with v hv
        exact (hasDerivAt_rawSpectral (half_pos hc) ha hv
          (fun ρ hρ => (HS r hr hRR s hs.1 ρ hρ).trans_eq (by ring))).deriv.symm
      have HDer' := (HDer s (X s) hs.1 z hz).congr_of_eventuallyEq HH.symm
      exact ⟨HDer'.differentiableAt,by rw [HDer'.deriv]; exact HBound s (X s) hs.1 z hz⟩
    have H := norm_image_sub_le_quadratic_of_deriv_zero hU (convex_closedBall _ _)
      Hss.1 hDat.1 (fun z hz => (HSraw z hz).differentiableAt) H₂
      ((HEq (w s) Hss.1).trans Hss.2)
    simpa only [norm_sub_rev (S s (w t)) (S s (w s)),norm_sub_rev (w t) (w s)] using H
  have HPhase := hasDerivAt_of_stationary_path hU hL hTime0 hWlip hQuad
  let p := thetaMellinSymbol_logTimeSlope q t ((a:ℂ)*w t)
  let v := (w t+p/(a:ℂ)).im
  refine ⟨hDat.2,hW,v,Complex.imCLM.hasFDerivAt.comp_hasDerivAt t HPhase,?_⟩
  have HP : ‖p‖≤C*(a:ℝ)/Real.log (q:ℝ) := by
    simpa only [iteratedDeriv_zero] using HCq r hr hRR t htV.1 (w t) (hGeo _ hDat.1)
  have HH : ‖p/(a:ℂ)‖≤C/Real.log (q:ℝ) := by
    rw [norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ ha).mpr
    exact HP.trans_eq (by ring)
  have HIm : |(w t).im-mellinSaddleHeight|≤‖w t-mellinBaseUpperSaddle‖ := by
    simpa only [Complex.sub_im,mellinBaseUpperSaddle_im] using
      (Complex.abs_im_le_norm (w t-mellinBaseUpperSaddle))
  have HI := HIm.trans hW
  unfold v
  rw [Complex.add_im,add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add HI ((Complex.abs_im_le_norm _).trans HH))

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinActualPhase_speed_of_RR
