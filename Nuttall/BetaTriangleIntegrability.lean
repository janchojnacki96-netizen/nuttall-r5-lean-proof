import Nuttall.DoubleBetaMoment
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Nuttall

open MeasureTheory Set

private theorem measurable_betaTriangleProduct (a b : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (betaTriangleProduct a b f) := by
  let V : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  have hV : MeasurableSet V := measurableSet_le measurable_fst measurable_snd
  have E : betaTriangleProduct a b f =
      V.indicator (fun z : ℝ × ℝ => z.1^a*(z.2-z.1)^b*f z.2) := by
    funext z
    by_cases h : z.1 ≤ z.2 <;> simp [betaTriangleProduct,V,indicator_apply,h]
  rw [E]
  exact (((measurable_fst.pow_const a).mul
    ((measurable_snd.sub measurable_fst).pow_const b)).mul (hf.comp measurable_snd)).indicator hV

/-- Finiteness of the scalar moment of order a+b+1 gives absolute
integrability on the triangular domain used to pair the factors. -/
theorem integrable_betaTriangleProduct (a b : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun s => s^(a+b+1)*f s) (Ici (0:ℝ)) volume) :
    Integrable (betaTriangleProduct a b f)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  let C : ℝ := (a.factorial:ℝ)*b.factorial/((a+b+1).factorial:ℝ)
  let F (x s : ℝ) := betaTriangleProduct a b f (x,s)
  have he (s : ℝ) : (fun x => F x s) =
      (Iic s).indicator (fun x => x^a*(s-x)^b*f s) := by
    funext x
    by_cases h : x ≤ s <;> simp [F,betaTriangleProduct,indicator_apply,h]
  have hset (s : ℝ) : μ.restrict (Iic s) = volume.restrict (Icc 0 s) := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ici_inter_Iic]
  apply (integrable_prod_iff' (measurable_betaTriangleProduct a b hf).aestronglyMeasurable).2
  constructor
  · apply Filter.Eventually.of_forall
    intro s
    change Integrable (fun x => F x s) μ
    rw [he,integrable_indicator_iff measurableSet_Iic]
    change Integrable _ (μ.restrict (Iic s))
    rw [hset]
    exact Continuous.integrableOn_Icc (by fun_prop)
  · have hJ : Integrable (fun s => C * ‖s^(a+b+1)*f s‖) μ := hi.norm.const_mul C
    refine hJ.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs' : 0 ≤ s := hs
    change C*‖s^(a+b+1)*f s‖ = ∫ x, ‖F x s‖ ∂μ
    have hpoint (x : ℝ) := congrFun (he s) x
    simp_rw [hpoint]
    rw [show (fun x => ‖(Iic s).indicator (fun x => x^a*(s-x)^b*f s) x‖) =
        (Iic s).indicator (fun x => ‖x^a*(s-x)^b*f s‖) by
          funext x
          by_cases h : x ∈ Iic s <;> simp [indicator_apply,h]]
    rw [integral_indicator measurableSet_Iic]
    change _ = ∫ x, ‖x^a*(s-x)^b*f s‖ ∂μ.restrict (Iic s)
    rw [hset]
    have hn : (fun x => ‖x^a*(s-x)^b*f s‖) =ᵐ[volume.restrict (Icc 0 s)]
        (fun x => x^a*(s-x)^b*‖f s‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
        (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)), Real.norm_eq_abs]
    rw [integral_congr_ae hn,integral_mul_const,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs']
    by_cases hs₀ : 0<s
    · rw [integral_scaled_natBeta a b hs₀,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (pow_nonneg hs' _),Real.norm_eq_abs]
      exact (mul_assoc _ _ _).symm
    · obtain rfl : s=0 := le_antisymm (le_of_not_gt hs₀) hs'
      simp

#print axioms integrable_betaTriangleProduct

end Nuttall
