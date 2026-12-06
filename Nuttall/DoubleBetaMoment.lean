import Nuttall.NatBetaMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Nuttall

open MeasureTheory Set

private theorem integral_tail_shift_add (x : ℝ) (F : ℝ → ℝ) :
    (∫ y in Ici (0:ℝ),F (y+x)) = ∫ s in Ici x,F s := by
  let e := MeasurableEquiv.addRight x
  have hp : MeasurePreserving e volume volume := ⟨e.measurable,map_add_right_eq_self volume x⟩
  have he : e ⁻¹' Ici x = Ici (0:ℝ) := by
    ext y
    change x ≤ y+x ↔ 0 ≤ y
    constructor <;> intro H <;> linarith
  have hm : MeasurePreserving e (volume.restrict (Ici (0:ℝ))) (volume.restrict (Ici x)) := by
    simpa only [he] using hp.restrict_preimage (s := Ici x) measurableSet_Ici
  exact hm.integral_comp' F

noncomputable def betaTriangleProduct (a b : ℕ) (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (Ici z.1).indicator (fun s => z.1^a*(s-z.1)^b*f s) z.2

/-- Pairing the two half-axis moments by t=x+y. The integrability
hypothesis is the absolute integrability of the actual triangular
product integral, not an assumption about its sign or value. -/
theorem double_beta_moment (a b : ℕ) (f : ℝ → ℝ)
    (hi : Integrable (betaTriangleProduct a b f)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) :
    (∫ x in Ici (0:ℝ),x^a*(∫ y in Ici (0:ℝ),f (x+y)*y^b)) =
      ((a.factorial:ℝ)*b.factorial/((a+b+1).factorial:ℝ)) *
        (∫ s in Ici (0:ℝ),s^(a+b+1)*f s) := by
  let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
  let C : ℝ := (a.factorial:ℝ)*b.factorial/((a+b+1).factorial:ℝ)
  let F (x s : ℝ) := betaTriangleProduct a b f (x,s)
  have hleft : (∫ x, ∫ s,F x s ∂μ ∂μ) =
      ∫ x in Ici (0:ℝ),x^a*(∫ y in Ici (0:ℝ),f (x+y)*y^b) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    dsimp only [F,betaTriangleProduct]
    rw [integral_indicator measurableSet_Ici]
    change (∫ s, x^a*(s-x)^b*f s ∂μ.restrict (Ici x)) = _
    rw [show μ.restrict (Ici x) = volume.restrict (Ici x) from
        Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hx)]
    rw [← integral_tail_shift_add x,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [show y+x-x=y by ring, add_comm y x]
    ring
  have hright : (∫ s, ∫ x,F x s ∂μ ∂μ) =
      ∫ s in Ici (0:ℝ),C*(s^(a+b+1)*f s) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have H : (fun x => F x s) =
        (Iic s).indicator (fun x => x^a*(s-x)^b*f s) := by
      funext x
      by_cases h : x ≤ s <;> simp [F,betaTriangleProduct,indicator_apply,h]
    rw [H,integral_indicator measurableSet_Iic]
    change (∫ x,x^a*(s-x)^b*f s ∂μ.restrict (Iic s)) = _
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,Ici_inter_Iic,integral_mul_const,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]
    by_cases h : 0 < s
    · rw [integral_scaled_natBeta a b h]
      exact mul_assoc _ _ _
    · have hs' : 0 ≤ s := hs
      have h' : s=0 := le_antisymm (le_of_not_gt h) hs'
      subst s
      simp
  calc
    _ = ∫ x, ∫ s,F x s ∂μ ∂μ := hleft.symm
    _ = ∫ s, ∫ x,F x s ∂μ ∂μ := integral_integral_swap hi
    _ = ∫ s in Ici (0:ℝ),C*(s^(a+b+1)*f s) := hright
    _ = _ := integral_const_mul _ _


/-- Factorial-normalized pairing over the open half-line, in the exact
convention used for the reciprocal moments. -/
theorem double_beta_moment_normalized (a b : ℕ) (f : ℝ → ℝ)
    (hi : Integrable (betaTriangleProduct a b f)
      ((volume.restrict (Ici (0:ℝ))).prod (volume.restrict (Ici (0:ℝ))))) :
    (∫ x in Ioi (0:ℝ), (x^a/(a.factorial:ℝ)) *
      (∫ y in Ioi (0:ℝ),f (x+y)*(y^b/(b.factorial:ℝ)))) =
      (∫ s in Ioi (0:ℝ),s^(a+b+1)*f s)/((a+b+1).factorial:ℝ) := by
  simp_rw [← integral_Ici_eq_integral_Ioi]
  have hY (x : ℝ) :
      (∫ y in Ici (0:ℝ),f (x+y)*(y^b/(b.factorial:ℝ))) =
      (∫ y in Ici (0:ℝ),f (x+y)*y^b)/(b.factorial:ℝ) := by
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  simp_rw [hY,div_mul_div_comm]
  rw [integral_div,double_beta_moment a b f hi]
  have ha : (a.factorial:ℝ) ≠ 0 := by positivity
  have hb : (b.factorial:ℝ) ≠ 0 := by positivity
  have hab : ((a+b+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp [ha,hb,hab]

#print axioms double_beta_moment_normalized

#print axioms double_beta_moment

end Nuttall
