import Nuttall.PointWitnessIndependentReplay
import Nuttall.WitnessFourierReplayHeadroom

namespace Nuttall.PointWitnessArithmeticData

/-- Apply the exact replay guard directly to an unscaled moment.
The analytic radius must spend at most half the stored margin; the
integer difference between center proposals is much smaller. -/
theorem enclosure_of_unscaled_independent_replay (d : PointWitnessArithmeticData)
    {extra m p q j : ℕ} {offsets replay : Array ℤ}
    (hj : j<m) (hs : d.scale = 2^q) (hp : 576 ≤ p)
    (hc : d.checkPositiveCenterMargins extra (2^(p+1)) m offsets = true)
    (hr : d.checkPositiveCenterReplay extra m (2^576) offsets replay = true)
    {actual : ℝ}
    (hreal : |actual-((((2^extra:ℤ)*replay[j]?.getD 0:ℤ):ℝ)/(d.scale:ℝ))| ≤
      (2:ℝ)^((p:ℤ)-(q:ℤ))) :
    |(d.scale:ℝ)*actual-(d.coefficients[j]?.getD 0:ℤ)| ≤ (d.errorBound:ℝ) := by
  let c : ℝ := ((2^extra:ℤ)*replay[j]?.getD 0:ℤ)
  have he : (d.scale:ℝ) = (2:ℝ)^q := by rw [hs]; norm_cast
  have he₀ : 0 < (d.scale:ℝ) := by rw [he]; positivity
  have he' : (d.scale:ℝ)*(2:ℝ)^((p:ℤ)-(q:ℤ)) = (2:ℝ)^p := by
    rw [he,← zpow_natCast (2:ℝ) q,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show (q:ℤ)+((p:ℤ)-(q:ℤ))=(p:ℤ) by omega,zpow_natCast]
  have hres : |(d.scale:ℝ)*actual-c| ≤ (2:ℝ)^p := by
    rw [show (d.scale:ℝ)*actual-c = (d.scale:ℝ)*(actual-c/(d.scale:ℝ)) by
      field_simp [he₀.ne'] <;> ring,abs_mul,abs_of_pos he₀,← he']
    exact mul_le_mul_of_nonneg_left hreal he₀.le
  apply d.enclosure_of_independent_replay hj hc hr (err:=(2:ℝ)^p) _ hres
  exact_mod_cast witness_replay_scaled_headroom hp

#print axioms enclosure_of_unscaled_independent_replay

end Nuttall.PointWitnessArithmeticData
