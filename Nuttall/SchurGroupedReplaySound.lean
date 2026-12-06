import Nuttall.SchurGroupedNodeReplay
import Nuttall.SchurFineGroupSound

namespace Nuttall

open ScalarNormParameters (D)
open ScalarRankBlock (logScale)
open Set Polynomial
open scoped Polynomial

def SchurFineCellData.groupSamplesFast (c : SchurFineCellData)
    (R S K p rate : ℕ) : Bool :=
  let nodes := 2*rate*(S-1)
  let a := (c.sampleLo:ℚ)/D
  let b := (c.sampleHi:ℚ)/D
  let out := (c.signedLower:ℚ)/D
  decide (2 ≤ rate ∧ 0 < nodes ∧ out ≤ a-5*(b-a)/(8*(rate:ℚ)^2-10)) &&
  schurNodeExtremaGroupCheck (2^46) (R-1) (S-1) K p nodes a b

def SchurFineCellData.groupQuarterFast (c : SchurFineCellData) (R S K p rate : ℕ)
    (t : Array SchurBinUnits) : Bool :=
  schurFineWindowCheck logScale K p c.logLo c.logHi &&
    (schurCoarseWindowCheck R S K c.logLo c.logHi t ||
      (schurWindowCheckWithLower R S K c.logLo c.logHi t (some c.signedLower) &&
        c.groupSamplesFast R S K p rate))

theorem SchurFineCellData.groupQuarterFast_sound (c : SchurFineCellData) {R S l K p rate : ℕ}
    {u : ℝ} (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hv : schurV u ∈ Icc
       (schurVQuarter (schurVLow K) (schurVHigh K) p)
       (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hc : c.groupQuarterFast R S K p rate (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  simp only [SchurFineCellData.groupQuarterFast,Bool.and_eq_true,Bool.or_eq_true] at hc
  obtain ⟨hw, harith⟩ := hc
  have ⟨hLo,hHi⟩ := schurFineWindowCheck_sound hK hK' hw hu hv
  rcases harith with hcoarse | ⟨hscore,hall⟩
  · exact schur_coarseWindow_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hcoarse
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
    apply schur_windowWithLower_sound hR hRl hlS hl hK (by omega) hu hactive hno hLo hHi hscore
    intro s hs
    have hs' : s = c.signedLower := (Option.some.inj hs).symm
    subst s
    exact hSigned

#print axioms SchurFineCellData.groupQuarterFast_sound

end Nuttall
