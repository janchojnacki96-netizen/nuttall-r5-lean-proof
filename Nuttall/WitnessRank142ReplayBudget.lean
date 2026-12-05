import Nuttall.WitnessRank142ComponentBudgets

namespace Nuttall

/-- The arithmetic, alias, and spatial errors are far smaller than
the discrete sampling error. Keeping that headroom gives one
additional bit for the independent-center replay guard. -/
theorem rank142_replay_radius {actual half sampled folded replay : ℝ}
    (hSpatial : |actual-half| ≤ (2:ℝ)^(-84495:ℤ))
    (hAlias : |half-sampled| ≤ (2:ℝ)^(-4632:ℤ))
    (hDiscrete : |sampled-folded| ≤ (2:ℝ)^(-3582:ℤ))
    (hArithmetic : |replay-folded| ≤ (2:ℝ)^(-3728:ℤ)) :
    |actual-replay| ≤ (2:ℝ)^(-3581:ℤ) := by
  let e : ℝ := (2:ℝ)^(-3584:ℤ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hexp (k : ℤ) (hk : k≤ -3584) : (2:ℝ)^k ≤ e :=
    zpow_le_zpow_right₀ (by norm_num) hk
  have hD : (2:ℝ)^(-3582:ℤ) = 4*e := by
    dsimp [e]
    rw [show (4:ℝ) = (2:ℝ)^(2:ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
  have hR : (2:ℝ)^(-3581:ℤ) = 8*e := by
    dsimp [e]
    rw [show (8:ℝ) = (2:ℝ)^(3:ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
  have hs := hSpatial.trans (hexp _ (by decide))
  have ha := hAlias.trans (hexp _ (by decide))
  have hr := hArithmetic.trans (hexp _ (by decide))
  have hd := hDiscrete
  rw [hD] at hd
  rw [hR,show actual-replay =
    ((actual-half)+(half-sampled))+((sampled-folded)+(folded-replay)) by ring]
  refine (abs_add_le ..).trans ?_
  have h1 := (abs_add_le (actual-half) (half-sampled)).trans (add_le_add hs ha)
  have h2 := (abs_add_le (sampled-folded) (folded-replay)).trans
    (add_le_add hd (by simpa only [abs_sub_comm] using hr))
  exact (add_le_add h1 h2).trans (by linarith only [he])

#print axioms rank142_replay_radius

end Nuttall
