import Nuttall.SchurCoarseSound
import Nuttall.SchurFineReplay

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)
open Set

/-- All pieces for a fine Schur cell: the two checkers refer to the same
quarter, so the signed information is valid where the score uses it. -/
theorem SchurFineCellData.sound (c : SchurFineCellData) {R S l K p rate : ℕ} {u : ℝ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hv : schurV u ∈ Icc
      (schurVQuarter (schurVLow K) (schurVHigh K) p)
      (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hc : c.check R S l K p rate (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  simp only [SchurFineCellData.check,Bool.and_eq_true] at hc
  obtain ⟨⟨hc₁,hc₂⟩,hc₃⟩ := hc
  have ⟨hLo,hHi⟩ := schurFineWindowCheck_sound hK hK' hc₁ hu hv
  have hSigned := schurFineLowerCheck_sound (by decide : 0 < 2^46) hl hK hK' hp hu hv hc₂
  apply schur_windowWithLower_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hc₃
  intro s hs
  have hs' : s = c.signedLower := (Option.some.inj hs).symm
  subst s
  simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hSigned

theorem SchurFineCellData.mixed_sound (c : SchurFineCellData) {R S l K p rate : ℕ} {u : ℝ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hv : schurV u ∈ Icc
      (schurVQuarter (schurVLow K) (schurVHigh K) p)
      (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hc : c.mixedCheck R S l K p rate (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  simp only [SchurFineCellData.mixedCheck,Bool.or_eq_true,Bool.and_eq_true] at hc
  rcases hc with ⟨hw,hc⟩ | hf
  · have ⟨hLo,hHi⟩ := schurFineWindowCheck_sound hK hK' hw hu hv
    exact schur_coarseWindow_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hc
  · exact c.sound hR hRl hlS hl hK hK' hp hu hactive hno hv hf

#print axioms SchurFineCellData.sound

end Nuttall
