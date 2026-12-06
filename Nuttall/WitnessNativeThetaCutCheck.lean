import Nuttall.WitnessNativeThetaPowerState

namespace Nuttall

open W5

/-- Check the Gaussian stopping criterion at independent working
precision. Target precision p generally cannot resolve a threshold
of 2^(-2p-40); the enclosure uses scale 2^P instead. -/
def witnessNativeThetaCutCheck (P p k : ℕ) (q : FixedIntInterval) : Bool :=
  let D : ℤ := (2:ℤ)^P
  let v := (witnessThetaPowerState D q k).1
  decide (v.hi*(2:ℤ)^(2*p+40) ≤ D)

theorem witnessNativeThetaCutCheck_sound {P p k : ℕ} {q : FixedIntInterval} {X : ℝ}
    (hq : (q.asQInterval ((2:ℤ)^P)).ContainsReal (Real.exp (-X)))
    (h : witnessNativeThetaCutCheck P p k q = true) :
    Real.exp (-X*((k+1:ℕ):ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40) := by
  let D : ℤ := (2:ℤ)^P
  let v := (witnessThetaPowerState D q k).1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hP : 0 < (2:ℝ)^(2*p+40) := by positivity
  have H := witnessThetaPowerState_contains_gaussian D hD hq k
  have hI : v.hi*(2:ℤ)^(2*p+40) ≤ D := by
    exact of_decide_eq_true h
  have hr : (v.hi:ℝ)*(2:ℝ)^(2*p+40) ≤ (D:ℝ) := by exact_mod_cast hI
  have hB : (v.hi:ℝ)/(D:ℝ) ≤ ((2:ℝ)^(2*p+40))⁻¹ := by
    rw [← one_div,div_le_div_iff₀ hDr hP,one_mul]
    exact hr
  have he : (2:ℝ)^(-2*(p:ℤ)-40) = ((2:ℝ)^(2*p+40))⁻¹ := by
    rw [show -2*(p:ℤ)-40 = -((2*p+40:ℕ):ℤ) by push_cast; ring,zpow_neg,zpow_natCast]
  rw [he]
  apply le_trans _ hB
  simpa only [v,FixedIntInterval.asQInterval,Rat.cast_div,Rat.cast_intCast] using H.2

#print axioms witnessNativeThetaCutCheck_sound

end Nuttall
