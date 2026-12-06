import Nuttall.WitnessNativeRank142MeshInputs
import Nuttall.WitnessNativeMassMeshReplayPrepared

namespace Nuttall

open W5

/-- Turn the exact prepared scan into inequalities for the genuine kernel
at every point of the rank-142 half-period grid. -/
theorem rank142_massReplay_sound (terms : ℕ → ℕ) (mass : ℕ → ℤ)
    (H : witnessNativeMassMeshReplayPrepared rank142MeshPrecision 800 13 16384
      ((2:ℤ)^5000) 1024 rank142MeshPi rank142MeshInit rank142MeshDelta
      ⟨rank142MeshStep,rank142MeshStep⟩ terms mass = true) :
    ∀ j < 16384,
      |(mass j:ℝ)/(((2:ℤ)^5000):ℝ) -
        (6/32768:ℝ) * W5.Phi ((j:ℝ)*(6/32768))| ≤
        (1024:ℝ)/(((2:ℤ)^5000):ℝ) := by
  rw [witnessNativeMassMeshReplayPrepared_eq] at H
  have ha : (⟨rank142MeshStep,rank142MeshStep⟩ : QInterval).ContainsReal (6/32768) := by
    norm_num [QInterval.ContainsReal, rank142MeshStep]
  have h := witnessNativeMassMeshReplayFast_sound (by decide : 1 ≤ 800)
    (by positivity : 0 < (2:ℤ)^5000) (le_refl (0:ℝ))
    (by norm_num : (0:ℝ) ≤ 6/32768) rank142MeshPi_contains
    rank142MeshInit_contains rank142MeshDelta_contains ha terms mass H
  simpa only [zero_add, Int.cast_pow, Int.cast_ofNat] using h

#print axioms rank142_massReplay_sound

end Nuttall
