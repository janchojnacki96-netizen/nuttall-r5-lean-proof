import Nuttall.SchurGroupedReplaySound

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)
open Set Polynomial
open scoped Polynomial

/-- Use a certified cutoff to shorten the log window entering the
matrix bound, while retaining the complete quarter for interpolation. -/
def SchurFineCellData.groupQuarterCappedFast (c : SchurFineCellData)
    (R S K p rate cap : ℕ) (t : Array SchurBinUnits) : Bool :=
  let hi := min c.logHi cap
  schurFineWindowCheck logScale K p c.logLo c.logHi &&
    (schurCoarseWindowCheck R S K c.logLo hi t ||
      (schurWindowCheckWithLower R S K c.logLo hi t (some c.signedLower) &&
        c.groupSamplesFast R S K p rate))

theorem SchurFineCellData.groupQuarterCappedFast_sound (c : SchurFineCellData) {R S l K p rate cap : ℕ}
    {u : ℝ} (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hv : schurV u ∈ Icc
       (schurVQuarter (schurVLow K) (schurVHigh K) p)
       (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hcap : (logScale:ℝ)*(2*u) ≤ (cap:ℝ))
    (hc : c.groupQuarterCappedFast R S K p rate cap (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  simp only [SchurFineCellData.groupQuarterCappedFast,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨hw, harith⟩ := hc
  have ⟨hLo,hHi⟩ := schurFineWindowCheck_sound hK hK' hw hu hv
  have hHi' : (logScale:ℝ)*(2*u) ≤ ((min c.logHi cap : ℕ):ℝ) := by
    simpa only [Nat.cast_min] using le_min hHi hcap
  rcases harith with hcoarse | ⟨hscore,hall⟩
  · exact schur_coarseWindow_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi' hcoarse
  · simp only [SchurFineCellData.groupSamplesFast,Bool.and_eq_true,decide_eq_true_eq] at hall
    obtain ⟨⟨hq,hN,hout⟩,hsample⟩ := hall
    have H := Rat.cast_mono (K := ℝ) hout
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_intCast] at H
    have hsample' := schurNodeExtremaGroup_sound (by decide : 0 < 2^46)
      (by omega : R-1 ≤ l) (by omega : l ≤ S-1) hK hK' hp hN hsample
    simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at hsample'
    have hsize : 2*rate*l ≤ 2*rate*(S-1) := Nat.mul_le_mul_left _ (by omega)
    have hSigned := H.trans (schurSigned_lower_of_samples (K:=K) hl hq hN hsize hu hv
      (schurV_quarter_order (schurVLow_lt_high hK) hp).2.1 hsample')
    apply schur_windowWithLower_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi' hscore
    intro s hs
    have hs' : s = c.signedLower := (Option.some.inj hs).symm
    subst s
    exact hSigned

#print axioms SchurFineCellData.groupQuarterCappedFast_sound

end Nuttall
