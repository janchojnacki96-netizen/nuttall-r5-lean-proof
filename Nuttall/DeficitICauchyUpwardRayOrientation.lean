import Nuttall.DeficitICauchyRayPhysicalDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Part I, §§4, 6, 7: exact upward orientation on the two physical
vertical tails. Lower outward arclength reverses the traversal, but
the upward integral still has numerator +i on that tail. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set

noncomputable section

private theorem upwardRay_translate_Ioi (b : ℝ) (f : ℝ → ℂ) :
    (∫ y in Ioi b,f y) = ∫ s in Ioi 0,f (s+b) := by
  let T (s : ℝ) := s+b
  have hp : MeasurePreserving T volume volume := measurePreserving_add_right volume b
  have hpre : T ⁻¹' Ioi b = Ioi 0 := by
    ext s
    change (b<s+b) ↔ 0<s
    constructor <;> intro h <;> linarith
  have H := hp.restrict_preimage (measurableSet_Ioi (a := b))
  rw [hpre] at H
  exact (H.integral_comp (MeasurableEquiv.addRight b).measurableEmbedding f).symm

/-- The upper outward parametrization agrees with upward traversal.
The lower outward parametrization uses −i geometrically, but reflecting
the lower height integral reverses the integration limits. The actual
upward-oriented tangent factor is therefore +i on BOTH rays. -/
theorem cauchySourceTransform_upwardVerticalRay_pair (a b : ℝ) (F : ℂ → ℂ) (w : ℂ) :
    let V (y : ℝ) := (a:ℂ)+(y:ℂ)*I
    let oUp := V b
    let oDown := V (-b)
    ((∫ y in Ioi b,I*F (V y)/(V y-w)) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine oUp I)
        (cauchyRayPhysicalDensity oUp 1 I F) w) ∧
    ((∫ y in Iio (-b),I*F (V y)/(V y-w)) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine oDown (-I))
        (cauchyRayPhysicalDensity oDown (-1) I F) w) := by
  dsimp only
  let V (y : ℝ) := (a:ℂ)+(y:ℂ)*I
  let f (y : ℝ) := I*F (V y)/(V y-w)
  have heUp (s : ℝ) : V (s+b) = cauchySeparatedLine (V b) I s := by
    unfold V cauchySeparatedLine
    push_cast
    ring
  have heDown (s : ℝ) : V (-(s+b)) = cauchySeparatedLine (V (-b)) (-I) s := by
    unfold V cauchySeparatedLine
    push_cast
    ring
  constructor
  · change (∫ y in Ioi b,f y) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine (V b) I)
        (cauchyRayPhysicalDensity (V b) 1 I F) w
    rw [upwardRay_translate_Ioi b f]
    unfold cauchySourceTransform cauchyRayMeasure
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp only [f,heUp,cauchyRayPhysicalDensity,Complex.ofReal_one,one_mul]
  · change (∫ y in Iio (-b),f y) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine (V (-b)) (-I))
        (cauchyRayPhysicalDensity (V (-b)) (-1) I F) w
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi b f,
      upwardRay_translate_Ioi b (fun y => f (-y))]
    unfold cauchySourceTransform cauchyRayMeasure
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp only [f,heDown,cauchyRayPhysicalDensity,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul]

end
end Nuttall.DeficitI
