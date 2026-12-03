import Nuttall.PhiBargmannPolarHaar
import Nuttall.PhiBargmannPolarTonelli

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev BargmannCircle := AddCircle (2*Real.pi)

/-- Product polar decomposition written in the order needed by
angular Bessel followed by two independent radial integrations. -/
theorem bargmann_lintegral_double_polar
    (F : ℂ → ℂ → ℝ≥0∞) (hf : Measurable (fun (z : Complex × Complex) => F z.1 z.2))
    [Fact (0 < 2*Real.pi)] :
    (∫⁻ z : ℂ, ∫⁻ w : ℂ, F z w) =
    ∫⁻ r : ℝ in Ioi 0, (ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi)) *
      ∫⁻ s : ℝ in Ioi 0, (ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) *
        ∫⁻ z : BargmannCircle × BargmannCircle,
          F ((r:ℂ)*fourier 1 z.1) ((s:ℂ)*fourier 1 z.2)
          ∂((@AddCircle.haarAddCircle (2*Real.pi) _).prod
            (@AddCircle.haarAddCircle (2*Real.pi) _)) := by
  let G (z : ℂ) := ∫⁻ w : ℂ, F z w
  have hG : Measurable G := hf.lintegral_prod_right'
  have hex (z : ℂ) : Measurable (F z) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have ih (z : ℂ) := bargmann_lintegral_polar_haar (F z) (hex z)
  rw [bargmann_lintegral_polar_haar G hG]
  change (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r *
    (ENNReal.ofReal (2*Real.pi) * ∫⁻ θ : BargmannCircle,
      (∫⁻ w : ℂ, F ((r:ℂ)*fourier 1 θ) w) ∂AddCircle.haarAddCircle)) = _
  simp_rw [ih]
  apply lintegral_congr
  intro r
  let H (θ : BargmannCircle) (s : ℝ) (φ : BargmannCircle) :=
    F ((r:ℂ)*fourier 1 θ) ((s:ℂ)*fourier 1 φ)
  have hcast : Measurable (fun s : ℝ => (s:ℂ)) := Complex.continuous_ofReal.measurable
  have hfour : Measurable (fun θ : BargmannCircle => fourier 1 θ) :=
    (fourier 1).continuous.measurable
  have hH : Measurable (fun p : (BargmannCircle × ℝ) × BargmannCircle =>
      H p.1.1 p.1.2 p.2) :=
    hf.comp ((measurable_const.mul (hfour.comp (measurable_fst.comp measurable_fst))).prodMk
      ((hcast.comp (measurable_snd.comp measurable_fst)).mul (hfour.comp measurable_snd)))
  have hb : Measurable (fun s : ℝ => ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) :=
    ENNReal.measurable_ofReal.mul measurable_const
  simp only [← mul_assoc]
  rw [bargmann_polar_tonelli_reorder H hH _ hb]

#print axioms bargmann_lintegral_double_polar

end
end Nuttall
