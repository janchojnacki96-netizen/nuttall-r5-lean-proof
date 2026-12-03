import Nuttall.SchurFineSound

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)
open Set

/-- The arithmetic needed for one fine quarter when the number of nodes is
chosen for the whole rank group, rather than separately for each degree. -/
def SchurFineCellData.groupLowerCheck (c : SchurFineCellData) (l K p rate nodes : ℕ) : Bool :=
  schurFineLowerCheck (2^46) l K p rate nodes
    ((c.sampleLo:ℚ)/D) ((c.sampleHi:ℚ)/D) ((c.signedLower:ℚ)/D)

def SchurFineCellData.groupQuarterCheck (c : SchurFineCellData) (R S K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  schurFineWindowCheck logScale K p c.logLo c.logHi &&
    (schurCoarseWindowCheck R S K c.logLo c.logHi t ||
      (schurWindowCheckWithLower R S K c.logLo c.logHi t (some c.signedLower) &&
        (List.range' (R-1) (S+1-R)).all fun l => c.groupLowerCheck l K p rate (2*rate*(S-1))))

theorem SchurFineCellData.groupQuarter_sound (c : SchurFineCellData) {R S l K p rate : ℕ}
    {u : ℝ} (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hv : schurV u ∈ Icc
       (schurVQuarter (schurVLow K) (schurVHigh K) p)
       (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hc : c.groupQuarterCheck R S K p rate (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  simp only [SchurFineCellData.groupQuarterCheck,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨hw, harith⟩ := hc
  have ⟨hLo,hHi⟩ := schurFineWindowCheck_sound hK hK' hw hu hv
  rcases harith with hcoarse | ⟨hscore,hall⟩
  · exact schur_coarseWindow_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hcoarse
  · have hm : l ∈ List.range' (R-1) (S+1-R) := by
      rw [List.mem_range'_1]
      omega
    have hc₂ := List.all_eq_true.mp hall l hm
    have hSigned := schurFineLowerCheck_sound (by decide : 0 < 2^46) hl hK hK' hp hu hv hc₂
    apply schur_windowWithLower_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hscore
    intro s hs
    have hs' : s = c.signedLower := (Option.some.inj hs).symm
    subst s
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hSigned

#print axioms SchurFineCellData.groupQuarter_sound

end Nuttall
