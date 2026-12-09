import Nuttall.BetaPairedIntegrability

namespace Nuttall

open MeasureTheory Set

private theorem integrable_supported_density_pow {f : ℝ → ℝ}
    (hzero : ∀ t≤0, f t=0) (n : ℕ)
    (hi : IntegrableOn (fun t => t^n*f t) (Ioi (0:ℝ)) volume) :
    Integrable (fun t => t^n*f t) volume := by
  have H := hi.integrable_indicator measurableSet_Ioi
  refine H.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 0<t
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
  · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from ht)]
    simp [hzero t (le_of_not_gt ht)]

/-- Every translated inner integrand in double Andréief is integrable,
even for x<0. We use only the zeroth and the n-th moments of the density. -/
theorem integrable_shifted_density_pow {f : ℝ → ℝ} (hf : Measurable f)
    (hzero : ∀ t≤0, f t=0)
    (h0 : IntegrableOn f (Ioi (0:ℝ)) volume)
    (n : ℕ) (hn : IntegrableOn (fun t => t^n*f t) (Ioi (0:ℝ)) volume) (x : ℝ) :
    IntegrableOn (fun y => f (x+y)*y^n) (Ioi (0:ℝ)) volume := by
  have hF : Integrable f volume := by
    simpa using integrable_supported_density_pow hzero 0 (by simpa using h0)
  have hFn := integrable_supported_density_pow hzero n hn
  let B : ℝ := (1+|x|)^n
  have H : Integrable (fun t => B*(‖f t‖ + ‖t^n*f t‖)) volume :=
    (hF.norm.add hFn.norm).const_mul B
  have hshift : Integrable (fun t => f t*(t-x)^n) volume := by
    refine H.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    apply Filter.Eventually.of_forall
    intro t
    have H₀ : |t-x| ≤ (1+|x|)*max 1 |t| := by
      calc
        _ ≤ |t|+|x| := by simpa [sub_eq_add_neg,abs_neg] using abs_add_le t (-x)
        _ ≤ max 1 |t| + |x| *max 1 |t| := by
          exact add_le_add (le_max_right _ _) (by
            simpa using mul_le_mul_of_nonneg_left (le_max_left 1 |t|) (abs_nonneg x))
        _ = _ := by ring
    have hP : |t-x|^n ≤ B*(1+|t|^n) := by
      refine (pow_le_pow_left₀ (abs_nonneg _) H₀ _).trans ?_
      rw [mul_pow]
      change B*(max 1 |t|)^n ≤ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 1 |t| with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h,one_pow]
        exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
    simp only [B,norm_mul,Real.norm_eq_abs,abs_pow]
    calc
      _ ≤ |f t| *(B*(1+|t|^n)) := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
      _ = _ := by dsimp [B]; ring
  let e := MeasurableEquiv.addRight x
  have hp : MeasurePreserving e volume volume := ⟨e.measurable,map_add_right_eq_self volume x⟩
  have he : e ⁻¹' Ioi x = Ioi (0:ℝ) := by
    ext y
    change x < y+x ↔ 0<y
    constructor <;> intro H' <;> linarith
  have hm : MeasurePreserving e (volume.restrict (Ioi (0:ℝ))) (volume.restrict (Ioi x)) := by
    simpa only [he] using hp.restrict_preimage (s:=Ioi x) measurableSet_Ioi
  have H' := hm.integrable_comp_of_integrable hshift.integrableOn
  refine H'.congr (Filter.Eventually.of_forall fun y => ?_)
  change f (y+x)*(y+x-x)^n = f (x+y)*y^n
  rw [add_sub_cancel_right,add_comm y x]

#print axioms integrable_shifted_density_pow

end Nuttall
