import Nuttall.PointWitnessMixedJet
import Nuttall.PhiPowerMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Nuttall

open MeasureTheory Set

private theorem witness_shift_integral (t : ℝ) (f : ℝ → ℝ) :
    (∫ u in Ici (0:ℝ), f (u+t)) = ∫ s in Ici t, f s := by
  let e := MeasurableEquiv.addRight t
  have hp : MeasurePreserving e volume volume := ⟨e.measurable,map_add_right_eq_self volume t⟩
  have he : e ⁻¹' Ici t = Ici (0:ℝ) := by
    ext y
    change t ≤ y+t ↔ 0 ≤ y
    constructor <;> intro H <;> linarith
  have hm : MeasurePreserving e (volume.restrict (Ici (0:ℝ))) (volume.restrict (Ici t)) := by
    simpa only [he] using hp.restrict_preimage (s := Ici t) measurableSet_Ici
  exact hm.integral_comp' f

/-- The nonnegative index in the fixed-point witness is the scaled
normalized moment of the shifted theta kernel. -/
theorem pointWitnessScaledHankel_eq_moment {L t : ℝ} (ht : 0 ≤ t)
    {m p s : ℕ} (i j : Fin p) (h : i.val+j.val+s+1=m) :
    pointWitnessScaledHankel L m p t i j =
      ∫ u in Ici (0:ℝ), W5.Phi (t+u)*((L*u)^s/(s.factorial:ℝ)) := by
  have hk : i.val+j.val ≤ m := by omega
  have hm : m-(i.val+j.val) = s+1 := by omega
  have hz : (m:ℤ)-1-(i.val:ℤ)-(j.val:ℤ) = (s:ℤ) := by omega
  rw [pointWitnessScaledHankel, Matrix.of_apply, pointWitnessHankel, Matrix.of_apply,
    pointWitnessJet, if_pos hk, hm, hz, zpow_natCast, psi_succ_eq_phi_power_moment s t ht,
    ← witness_shift_integral t, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [show u+t-t=u by ring, add_comm u t, mul_pow]
  ring

/-- The negative index is a derivative, including the junction
s=-1 at which the entry is Phi itself. -/
theorem pointWitnessScaledHankel_eq_phi_deriv {L t : ℝ}
    {m p d : ℕ} (i j : Fin p) (h : i.val+j.val=m+d) :
    pointWitnessScaledHankel L m p t i j =
      L^(-1-(d:ℤ))*((-1:ℝ)^d*iteratedDeriv d W5.Phi t) := by
  have hz : (m:ℤ)-1-(i.val:ℤ)-(j.val:ℤ) = -1-(d:ℤ) := by omega
  rw [pointWitnessScaledHankel, Matrix.of_apply, pointWitnessHankel, Matrix.of_apply, hz,
    pointWitnessJet]
  by_cases hd : d=0
  · subst d
    have H : i.val+j.val = m := by omega
    rw [H]
    simp [psi]
  · have H : ¬ i.val+j.val ≤ m := by omega
    rw [if_neg H, show i.val+j.val-m = d by omega]

#print axioms pointWitnessScaledHankel_eq_moment
#print axioms pointWitnessScaledHankel_eq_phi_deriv

end Nuttall
