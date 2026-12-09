import Nuttall.LimitTwoMellinActualEnvelope

/-! Two-sided quantitative curvature of the actual upper envelope,
with fixed ratio less than two, as needed in (12.1). -/
namespace Nuttall.LimitTwo

open Complex Set Filter Metric
open scoped Topology

noncomputable def mellinEnvelopeCurvature (J : ℂ) : ℝ := ((-(4:ℂ)*J)⁻¹).re/4

private theorem mellinEnvelopeCurvature_continuousAt_base :
    ContinuousAt mellinEnvelopeCurvature (mellinBasePhaseZZ mellinBaseUpperSaddle) := by
  let J := mellinBasePhaseZZ mellinBaseUpperSaddle
  have HJ : J≠0 := by
    intro H
    have hRe : J.re=Real.pi^2/64 := by
      unfold J
      rw [mellinBasePhaseZZ_at_upperSaddle]
      simp [Complex.add_re,Complex.mul_re,pow_two]
    rw [H,Complex.zero_re] at hRe
    have Hp : 0<Real.pi^2/64 := by positivity [Real.pi_pos]
    exact Hp.ne' hRe.symm
  have H : (fun v : ℂ => -(4:ℂ)*v) J ≠ 0 := mul_ne_zero (by norm_num) HJ
  unfold mellinEnvelopeCurvature
  exact (Complex.continuous_re.continuousAt.comp
    (((continuousAt_const.mul continuousAt_id).inv₀ H))).div_const _

/-- Same physical branch, with the explicit choices 3/4 and 5/4 of the
base curvature magnitude as the lower and upper positive constants. -/
theorem eventually_mellinActualEnvelope_curvature_fixed_with_margin_of_RR (T dExt : ℝ) (hExt : 0<dExt) :
    ∃ η R : ℝ, 0<η ∧ 0<R ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ t∈Ioc (0:ℝ) T,
        ∃ w : ℝ → ℂ,
          (∀ x : ℝ, |x|≤η →
            w x∈closedBall mellinBaseUpperSaddle dExt ∧ mellinPerturbedPhaseZ q t x (w x)=0 ∧
              ∀ z∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x z=0 → z=w x) ∧
          (∀ x : ℝ, |x|<η →
            let H (v : ℝ) := (mellinPerturbedPhase q t v (w v)).re
            let J := (iteratedDeriv 2 (mellinPerturbedPhase q t 0)) (w x)
            HasDerivAt H ((w x).re/4) x ∧
            HasDerivAt (deriv H) (mellinEnvelopeCurvature J) x ∧
              -(5*(1/(1+(Real.pi/2)^2))/4)≤mellinEnvelopeCurvature J ∧
              mellinEnvelopeCurvature J≤-(3*(1/(1+(Real.pi/2)^2))/4)) := by
  let γ := 1/(1+(Real.pi/2)^2)
  let A := 3*γ/4
  let B := 5*γ/4
  let J₀ := mellinBasePhaseZZ mellinBaseUpperSaddle
  have hγ : 0<γ := by unfold γ; positivity
  have hA : 0<A := by unfold A; positivity
  have hB : B<2*A := by unfold A B; linarith only [hγ]
  have H₀ : mellinEnvelopeCurvature J₀ = -γ := mellinBaseEnvelope_curvature
  have HN : {J : ℂ | mellinEnvelopeCurvature J∈Ioo (-B) (-A)}∈𝓝 J₀ :=
    mellinEnvelopeCurvature_continuousAt_base.eventually (Ioo_mem_nhds
      (show -B<mellinEnvelopeCurvature J₀ by rw [H₀]; unfold B; linarith only [hγ])
      (show mellinEnvelopeCurvature J₀< -A by rw [H₀]; unfold A; linarith only [hγ]))
  obtain ⟨e,he,HE⟩ := Metric.mem_nhds_iff.mp HN
  have hJ₀ : mellinBaseUpperSaddle ≠ 0 := by
    intro h
    have H := mellinBaseUpperSaddle_im
    simp [h] at H
    exact mellinSaddleHeight_pos.ne' H.symm
  have HD : {z : ℂ | mellinBasePhaseZZ z∈ball J₀ (e/2)}∈𝓝 mellinBaseUpperSaddle :=
    (mellinBasePhaseZZ_hasDerivAt hJ₀).continuousAt.eventually
      (ball_mem_nhds _ (half_pos he))
  obtain ⟨d,hd,HD'⟩ := Metric.mem_nhds_iff.mp HD
  let c := mellinSaddleHeight/2
  let d₀ := min dExt (min (d/2) (mellinSaddleHeight/8))
  have hc : 0<c := half_pos mellinSaddleHeight_pos
  have hd₀ : 0<d₀ := lt_min hExt (lt_min (half_pos hd) (by positivity [mellinSaddleHeight_pos]))
  have hd₁ : d₀≤d/2 := (min_le_right ..).trans (min_le_left ..)
  have hd₂ : d₀≤mellinSaddleHeight/8 := (min_le_right ..).trans (min_le_right ..)
  have hd₃ : d₀≤dExt := min_le_left ..
  obtain ⟨η,R,hη,hR,Hcurv⟩ := eventually_mellinActualEnvelope_strict_concavity_with_margin_of_RR T d₀ hd₀
  obtain ⟨K,hK,HK⟩ := eventually_thetaMellinCanonicalLog_of_RR T c hc 1
  let α := e/(4*K)
  have hα : 0<α := by unfold α; positivity
  refine ⟨η,R,hη,hR,?_⟩
  filter_upwards [Hcurv,HK,eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,
    eventually_thetaJacobiRootMass_le_of_RR T α hα,eventually_criticalFloor_bounds]
    with q Hcq HKq HS HM HF r hr hRR t ht
  obtain ⟨w,Hw,Hcurv⟩ := Hcq r hr hRR t ht
  refine ⟨w,?_,?_⟩
  · intro x hx
    have H := Hw x hx
    exact ⟨closedBall_subset_closedBall hd₃ H.1,H.2⟩
  intro x hx H J
  let z := w x
  let a := criticalWindowRadius q
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have hW := (Hw x hx.le).1
  have hD : dist z mellinBaseUpperSaddle ≤ d₀ := hW
  have hD' : z∈ball mellinBaseUpperSaddle d := by
    rw [mem_ball]
    exact (hD.trans hd₁).trans_lt (half_lt_self hd)
  have hIm : c≤|z.im| := by
    have H : |z.im-mellinSaddleHeight|≤d₀ := by
      rw [← mellinBaseUpperSaddle_im,← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by rwa [← dist_eq_norm])
    unfold c
    linarith only [(abs_le.mp H).1,le_abs_self z.im,hd₂,mellinSaddleHeight_pos]
  have hF : ‖mellinBasePhaseZZ z-J₀‖<e/2 := by
    have HH : mellinBasePhaseZZ z∈ball J₀ (e/2) := HD' hD'
    simpa only [mem_ball,dist_eq_norm] using HH
  have HLog : ‖iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ)‖≤e/4 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ ha]
    have H := (HKq r hr hRR t ht z hIm).2
    have HM' := HM r hr hRR t ht
    have HE : K*(α*(a:ℝ))=e/4*(a:ℝ) := by unfold α; field_simp
    exact H.trans ((mul_le_mul_of_nonneg_left HM' hK.le).trans_eq HE)
  have HJ : J=mellinBasePhaseZZ z+iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ) := by
    unfold J
    rw [iteratedDeriv_mellinPerturbedPhase hc ha hIm (HS r hr hRR t ht) (by norm_num : 0<(2:ℕ)),
      iteratedDeriv_mellinBasePhase_two (abs_pos.mp (hc.trans_le hIm))]
  have Hclose : J∈ball J₀ e := by
    rw [mem_ball,dist_eq_norm,HJ,add_sub_right_comm]
    have H := norm_add_le (mellinBasePhaseZZ z-J₀) (iteratedDeriv 2 (thetaMellinCanonicalLog q t) z/(a:ℂ))
    linarith only [H,hF,HLog,he]
  have HJ' : mellinEnvelopeCurvature J∈Ioo (-B) (-A) := HE Hclose
  have H := Hcurv x hx
  exact ⟨H.1,H.2.1,HJ'.1.le,HJ'.2.le⟩

theorem eventually_mellinActualEnvelope_curvature_fixed_of_RR (T : ℝ) :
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
            HasDerivAt (deriv H) (mellinEnvelopeCurvature J) x ∧
              -(5*(1/(1+(Real.pi/2)^2))/4)≤mellinEnvelopeCurvature J ∧
              mellinEnvelopeCurvature J≤-(3*(1/(1+(Real.pi/2)^2))/4)) := by
  obtain ⟨η,R,hη,hR,H⟩ := eventually_mellinActualEnvelope_curvature_fixed_with_margin_of_RR T 1 zero_lt_one
  refine ⟨η,R,hη,hR,?_⟩
  filter_upwards [H] with q HQ r hr hRR t ht
  obtain ⟨w,Hw,H⟩ := HQ r hr hRR t ht
  exact ⟨w,fun x hx => (Hw x hx).2,H⟩

theorem eventually_mellinActualEnvelope_curvature_of_RR (T : ℝ) :
    ∃ η R A B : ℝ, 0<η ∧ 0<R ∧ 0<A ∧ B<2*A ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r → ∀ t∈Ioc (0:ℝ) T,
        ∃ w : ℝ → ℂ,
          (∀ x : ℝ, |x|≤η →
            mellinPerturbedPhaseZ q t x (w x)=0 ∧
              ∀ z∈closedBall mellinBaseUpperSaddle R, mellinPerturbedPhaseZ q t x z=0 → z=w x) ∧
          (∀ x : ℝ, |x|<η →
            let H (v : ℝ) := (mellinPerturbedPhase q t v (w v)).re
            let J := (iteratedDeriv 2 (mellinPerturbedPhase q t 0)) (w x)
            HasDerivAt H ((w x).re/4) x ∧
            HasDerivAt (deriv H) (mellinEnvelopeCurvature J) x ∧
              -B≤mellinEnvelopeCurvature J ∧ mellinEnvelopeCurvature J≤-A) := by
  obtain ⟨η,R,hη,hR,H⟩ := eventually_mellinActualEnvelope_curvature_fixed_of_RR T
  let γ := 1/(1+(Real.pi/2)^2)
  have hγ : 0<γ := by unfold γ; positivity
  exact ⟨η,R,3*γ/4,5*γ/4,hη,hR,by positivity,by linarith only [hγ],H⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_mellinActualEnvelope_curvature_of_RR
