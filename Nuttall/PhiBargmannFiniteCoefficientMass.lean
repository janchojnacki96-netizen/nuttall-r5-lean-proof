import Nuttall.PhiBargmannPolarEnergyCompare
import Mathlib.Tactic.FunProp

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

private theorem measurable_bargmannPolarSections [Fact (0 < 2*Real.pi)]
    (F : ℂ → ℂ → ℝ≥0∞) (hF : Measurable (fun z : Complex × Complex => F z.1 z.2))
    (r : ℝ) :
    Measurable (fun p : ℝ × (BargmannCircle × BargmannCircle) =>
      F ((r:ℂ)*fourier 1 p.2.1) ((p.1:ℂ)*fourier 1 p.2.2)) := by
  let X := ℝ × (BargmannCircle × BargmannCircle)
  have hf : Continuous (fun x : BargmannCircle => fourier 1 x) := (fourier 1).continuous
  let z (p : X) := (r:ℂ)*fourier 1 p.2.1
  let w (p : X) := (p.1:ℂ)*fourier 1 p.2.2
  have hz : Measurable z := measurable_const.mul
    (hf.measurable.comp (measurable_fst.comp measurable_snd))
  have hw : Measurable w := (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
    (hf.measurable.comp (measurable_snd.comp measurable_snd))
  change Measurable ((fun p : Complex × Complex => F p.1 p.2) ∘
    (fun p : X => (z p,w p)))
  exact Measurable.comp (g:=fun p : Complex × Complex => F p.1 p.2)
    (f:=fun p : X => (z p,w p)) hF (hz.prodMk hw)

set_option maxHeartbeats 1500000 in
/-- Ordered Gaussian mass bounds any finite array of normalized Taylor coefficients. -/
theorem bargmann_finiteCoefficient_gaussianMass
    (A B C : ℝ) (S : Finset (ℕ × ℕ)) :
    (∑ i ∈ S, (ENNReal.ofReal (Real.pi^2*‖bargmannUnitCoefficient A B C i‖^2) *
      (i.1.factorial:ℝ≥0∞)) * (i.2.factorial:ℝ≥0∞)) ≤
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, ENNReal.ofReal (bargmannComplexGaussian A B C z w) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let F (z w : ℂ) := ENNReal.ofReal (bargmannComplexGaussian A B C z w)
  have hF : Measurable (fun z : Complex × Complex => F z.1 z.2) := by
    dsimp [F,bargmannComplexGaussian]
    fun_prop
  rw [← bargmann_finiteRadial_integral, bargmann_lintegral_double_polar F hF]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  let c := ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi)
  let G (s : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) *
      ∫⁻ θ : BargmannCircle × BargmannCircle,
        F ((r:ℂ)*fourier 1 θ.1) ((s:ℂ)*fourier 1 θ.2) ∂bargmannAngularMeasure
  have hG : Measurable G := by
    have H := measurable_bargmannPolarSections F hF r
    let μ : Measure (BargmannCircle × BargmannCircle) := bargmannAngularMeasure
    let J (s : ℝ) (θ : BargmannCircle × BargmannCircle) :=
      F ((r:ℂ)*fourier 1 θ.1) ((s:ℂ)*fourier 1 θ.2)
    have HM : Measurable (fun s : ℝ => ∫⁻ θ, J s θ ∂μ) :=
      Measurable.lintegral_prod_right' (f:=fun p => J p.1 p.2) (ν:=μ) H
    have HC : Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) :=
      ENNReal.measurable_ofReal.mul measurable_const
    exact HC.mul HM
  change _ ≤ c * ∫⁻ s : ℝ in Ioi 0, G s
  rw [← lintegral_const_mul c hG]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact bargmann_polar_energy_compare A B C S hr.le hs.le

#print axioms bargmann_finiteCoefficient_gaussianMass

end
end Nuttall
