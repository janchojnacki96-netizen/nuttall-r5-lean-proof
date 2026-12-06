import Nuttall.PointWitnessComplexActual
import Nuttall.PointWitnessComplexMomentEnvelope
import Nuttall.WitnessOriginSampleRealError

namespace Nuttall

/-- At the rank-142 origin the strip bound yields the discrete
periodization budget for the actual theta integrand. -/
theorem rank142_origin_sample_analytic (h_even : Function.Even W5.Phi) (s : ℕ) :
    let f := fun u : ℝ => witnessComplexMoment 0 256 s (u:ℂ)
    let g := fun u : ℝ => ∑' n : ℤ, f (u+(n:ℝ)*6)
    (∀ x : ℝ, 0 ≤ x → x ≤ 3 →
      |(g x).re-(f x).re| ≤ 4*(228*Real.exp (-59936))) ∧
      |(g 3).re| ≤ 5*(228*Real.exp (-59936)) := by
  dsimp only
  refine witnessOrigin_real_sample_and_nyquist_error
    (fun u : ℝ => witnessComplexMoment 0 256 s (u:ℂ))
    (C:=228*Real.exp (-59936)) (by positivity) ?_
  intro u hu
  have H := witness_complexMoment_exterior_le
    (phiWitnessComplex_even_realAxis_of_phi_even h_even)
    (t:=0) (L:=256) (by norm_num) (by norm_num) (by norm_num) s
    (z:=(u:ℂ)) (by simp) (by simpa only [Complex.ofReal_re,zero_add] using hu)
  norm_num at H ⊢
  exact H

#print axioms rank142_origin_sample_analytic

end Nuttall
