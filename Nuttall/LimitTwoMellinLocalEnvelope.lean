import Nuttall.LimitTwoMellinPhaseDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv

/-! The local envelope at an analytic stationary branch. This is a
parameter-local statement; uniform RR domains are assembled separately. -/
namespace Nuttall.LimitTwo

open Complex Filter
open scoped Topology

theorem mellinStationaryEnvelope_local {P : ℂ → ℂ} {z : ℂ} {x : ℝ}
    (hP : AnalyticAt ℂ P z) (hS : deriv P z+(x:ℂ)/4=0)
    (hD : deriv (deriv P) z≠0) :
    ∃ w : ℝ → ℂ, w x=z ∧
      (∀ᶠ u in 𝓝 x, deriv P (w u)+(u:ℂ)/4=0) ∧
      HasDerivAt w ((-(4:ℂ)*deriv (deriv P) z)⁻¹) x ∧
      (let F (u : ℝ) := P (w u)+(u:ℂ)*w u/4
       HasDerivAt F (z/4) x ∧
       HasDerivAt (deriv (fun u : ℝ => (F u).re))
         (((-(4:ℂ)*deriv (deriv P) z)⁻¹).re/4) x) := by
  let B (v : ℂ) := -(4:ℂ)*deriv P v
  have hBA : AnalyticAt ℂ B z := analyticAt_const.mul hP.deriv
  have hBd : HasDerivAt B (-(4:ℂ)*deriv (deriv P) z) z :=
    hP.deriv.differentiableAt.hasDerivAt.const_mul _
  have hBz : B z=(x:ℂ) := by unfold B; linear_combination -4*hS
  have hBd₀ : deriv B z≠0 := by
    rw [hBd.deriv]
    exact mul_ne_zero (by norm_num) hD
  let W := hBA.hasStrictDerivAt.localInverse B (deriv B z) z hBd₀
  let w (u : ℝ) := W (u:ℂ)
  let F (u : ℝ) := P (w u)+(u:ℂ)*w u/4
  have hw : w x=z := by
    unfold w
    rw [← hBz]
    exact mem_of_mem_nhds (s:={v : ℂ | W (B v)=v})
      (HasStrictDerivAt.eventually_left_inverse hBA.hasStrictDerivAt hBd₀)
  have hWA : AnalyticAt ℂ W (x:ℂ) := by
    rw [← hBz]
    exact hBA.analyticAt_localInverse hBd₀
  have hWd : HasDerivAt w ((-(4:ℂ)*deriv (deriv P) z)⁻¹) x := by
    have HH := HasStrictDerivAt.to_localInverse hBA.hasStrictDerivAt hBd₀
    rw [hBz] at HH
    have H' : HasDerivAt W (deriv B z)⁻¹ (x:ℂ) := HH.hasDerivAt
    rw [hBd.deriv] at H'
    exact H'.comp_ofReal
  have HB : ∀ᶠ u in 𝓝 x, B (w u)=(u:ℂ) := by
    have H := HasStrictDerivAt.eventually_right_inverse hBA.hasStrictDerivAt hBd₀
    rw [hBz] at H
    exact (Complex.continuous_ofReal.tendsto x).eventually H
  have HS : ∀ᶠ u in 𝓝 x, deriv P (w u)+(u:ℂ)/4=0 := by
    filter_upwards [HB] with u hu
    change -(4:ℂ)*deriv P (w u)=(u:ℂ) at hu
    linear_combination -(1/4:ℂ)*hu
  have hAway : ∀ᶠ u in 𝓝 x, AnalyticAt ℂ P (w u) ∧ AnalyticAt ℂ W (u:ℂ) := by
    have H₁ : ∀ᶠ u in 𝓝 x, AnalyticAt ℂ P (w u) :=
      ((show ContinuousAt w x from hWd.continuousAt).tendsto).eventually
        (hw ▸ hP.eventually_analyticAt)
    have H₂ : ∀ᶠ (u:ℝ) in 𝓝 x, AnalyticAt ℂ W (u:ℂ) :=
      (Complex.continuous_ofReal.tendsto x).eventually hWA.eventually_analyticAt
    exact H₁.and H₂
  have HF (u : ℝ) (hPA : AnalyticAt ℂ P (w u)) (hWu : AnalyticAt ℂ W (u:ℂ))
      (hS : deriv P (w u)+(u:ℂ)/4=0) :
      HasDerivAt F (w u/4) u := by
    have H₁ := hWu.differentiableAt.hasDerivAt.comp_ofReal
    have H₂ := hPA.differentiableAt.hasDerivAt.scomp u H₁
    have H₀ := (hasDerivAt_id (u:ℂ)).comp_ofReal
    have HH := H₂.add ((H₀.mul H₁).div_const (4:ℂ))
    convert HH using 1
    · rfl
    · dsimp only [id_eq]
      linear_combination -(deriv W (u:ℂ))*hS
  have hF' := HF x (hw ▸ hP) hWA (show deriv P (w x)+(x:ℂ)/4=0 from hw.symm ▸ hS)
  have Hder : (fun u => (w u).re/4) =ᶠ[𝓝 x] deriv (fun u => (F u).re) := by
    filter_upwards [hAway,HS] with u hu hs
    have HH := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (HF u hu.1 hu.2 hs)
    have HD := HH.deriv
    change deriv (fun u => (F u).re) u=(w u/4).re at HD
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re] at HD
    exact HD.symm
  refine ⟨w,hw,HS,hWd,?_,?_⟩
  · rw [← hw]
    exact hF'
  · have HH := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hWd).div_const (4:ℝ)
    exact HH.congr_of_eventuallyEq Hder.symm

/-- The actual base Hessian gives the numerical curvature printed
in §11. This is not an assumption about the perturbation. -/
theorem mellinBaseEnvelope_curvature :
    (((-(4:ℂ)*mellinBasePhaseZZ mellinBaseUpperSaddle)⁻¹).re/4) =
      -(1/(1+(Real.pi/2)^2)) := by
  rw [mellinBasePhaseZZ_at_upperSaddle,Complex.inv_re]
  have HP : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,Complex.add_re,Complex.add_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,zero_sub,pow_two,Complex.normSq_apply]
  have H : 0<Real.pi^2*65536+Real.pi^4*16384 := by positivity [Real.pi_pos]
  field_simp
  ring_nf
  field_simp [H.ne']
  ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinStationaryEnvelope_local
#print axioms Nuttall.LimitTwo.mellinBaseEnvelope_curvature
