import Nuttall.PointWitnessRank142NegativeReplay
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open W5
open private rank142JetPrecision rank142JetPiRaw rank142JetPi rank142JetExp
  from Nuttall.PointWitnessRank142NegativeReplay

private theorem rank142JetPrecision_pos : 0 < rank142JetPrecision := by
  unfold rank142JetPrecision
  positivity

private theorem rank142JetPiRaw_contains : rank142JetPiRaw.ContainsReal Real.pi :=
  witnessPiInterval_containsReal rank142JetPrecision_pos 1700

private theorem rank142JetPi_contains :
    (rank142JetPi.asQInterval rank142JetPrecision).ContainsReal Real.pi :=
  witnessFixedRound_containsReal rank142JetPrecision_pos rank142JetPiRaw_contains

private theorem rank142JetExp_contains :
    (rank142JetExp.asQInterval rank142JetPrecision).ContainsReal (Real.exp (-Real.pi)) := by
  unfold rank142JetExp
  apply witnessFixedRound_containsReal rank142JetPrecision_pos
  apply witnessExpIntervalLight_containsReal rank142JetPrecision_pos (by decide)
  · simpa only [Rat.cast_neg] using neg_le_neg rank142JetPiRaw_contains.2
  · simpa only [Rat.cast_neg] using neg_le_neg rank142JetPiRaw_contains.1
  · rw [abs_div, abs_neg, abs_of_nonneg Real.pi_pos.le]
    norm_num
    linarith only [Real.pi_lt_four]

private theorem rank142Jet_archive_budget :
    1+2^1931 ≤ centerArithmetic142.errorBound := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- All even negative-index entries are enclosed by the exact published
rank-142 archive tolerance. Odd entries are handled separately by parity. -/
theorem rank142_even_origin_enclosures (a : ℕ) (ha : 196 ≤ a) (hb : a < 283)
    (he : Even (a-196)) :
    |(256:ℝ)^(-1-((a-196:ℕ):ℤ)) *
      ((-1:ℝ)^(a-196)*iteratedDeriv (a-196) W5.Phi 0) -
      (centerArithmetic142.coefficients[a]?.getD 0:ℤ)/(centerArithmetic142.scale:ℝ)| ≤
        (centerArithmetic142.errorBound:ℝ)/(centerArithmetic142.scale:ℝ) := by
  obtain ⟨j,hj⟩ := he
  have hj' : j < 44 := by omega
  have haj : 196+2*j = a := by omega
  have hk : 2*j = a-196 := by omega
  have H := List.all_eq_true.mp rank142NegativeReplay_checked j (List.mem_range.mpr hj')
  have hp : (16:ℝ)*((5512:ℝ)+100) ≤ (174:ℝ)^2*Real.pi := by
    nlinarith only [Real.pi_gt_three]
  have En : Even (2*j) := ⟨j, by omega⟩
  have E := witnessEvenOriginJetFiniteInterval_check rank142JetPrecision_pos
    (by positivity : 0 < (2:ℤ)^5512) rank142JetPi_contains rank142JetExp_contains
    (P:=5512) (k:=2*j) (N:=174) (by decide) (by omega) En (by decide)
    (by simpa only [Nat.cast_ofNat] using hp) H
  have hd : (0:ℝ) < 2^5512 := by positivity
  have hscale : (centerArithmetic142.scale:ℝ) = (2:ℝ)^5512 := by
    exact_mod_cast witness142_origin_data.2
  have hbudget : (1:ℝ) + (2:ℝ)^1931 ≤ (centerArithmetic142.errorBound:ℝ) := by
    exact_mod_cast rank142Jet_archive_budget
  rw [hscale]
  have E' := E
  simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat,
    zpow_neg, zpow_ofNat] at E'
  rw [haj, hk] at E'
  apply E'.trans
  rw [← one_div, ← add_div]
  exact div_le_div_of_nonneg_right hbudget hd.le

#print axioms rank142_even_origin_enclosures

end Nuttall
