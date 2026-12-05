import Nuttall.PointWitnessNegativeJetShiftedRetained
import Nuttall.PointWitnessRank500NegativeJetShortTail
import Nuttall.PointWitnessRank500DyadicData
import Nuttall.WitnessGridIntervalCheck
import Nuttall.WitnessPiInterval
import Nuttall.WitnessExpIntervalLight
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open W5

private def rank500ShortJetScale : ℤ := (2:ℤ)^9216
private def rank500ShortJetPoint : ℚ := 15/8192
private def rank500ShortJetPi : FixedIntInterval :=
  witnessFixedRound rank500ShortJetScale (witnessPiInterval rank500ShortJetScale 2300)

private def rank500ShortJetExp : FixedIntInterval :=
  witnessFixedRound rank500ShortJetScale
    (witnessExpIntervalLight rank500ShortJetScale 1300 0 rank500ShortJetPoint rank500ShortJetPoint)

private def rank500ShortJetExpFour : FixedIntInterval :=
  witnessFixedRound rank500ShortJetScale
    (witnessExpIntervalLight rank500ShortJetScale 1300 0 (4*rank500ShortJetPoint) (4*rank500ShortJetPoint))

private def rank500ShortJetX : FixedIntInterval := rank500ShortJetPi.mul rank500ShortJetScale rank500ShortJetExpFour

private def rank500ShortJetQ : FixedIntInterval :=
  let X := rank500ShortJetX.asQInterval rank500ShortJetScale
  witnessFixedRound rank500ShortJetScale (witnessExpIntervalLight rank500ShortJetScale 1300 2 (-X.hi) (-X.lo))

private theorem rank500ShortJetScale_pos : 0 < rank500ShortJetScale := by
  unfold rank500ShortJetScale
  positivity

private theorem rank500ShortJetExp_sound :
    (rank500ShortJetExp.asQInterval rank500ShortJetScale).ContainsReal (Real.exp (15/8192)) := by
  unfold rank500ShortJetExp
  refine witnessFixedRound_containsReal rank500ShortJetScale_pos
    (witnessExpIntervalLight_containsReal rank500ShortJetScale_pos (by decide) ?_ ?_ ?_)
  all_goals norm_num [rank500ShortJetPoint, abs_of_nonneg]

private theorem rank500ShortJetExpFour_sound :
    (rank500ShortJetExpFour.asQInterval rank500ShortJetScale).ContainsReal (Real.exp (4*(15/8192))) := by
  unfold rank500ShortJetExpFour
  refine witnessFixedRound_containsReal rank500ShortJetScale_pos
    (witnessExpIntervalLight_containsReal rank500ShortJetScale_pos (by decide) ?_ ?_ ?_)
  all_goals norm_num [rank500ShortJetPoint, abs_of_nonneg]

private theorem rank500ShortJetX_sound :
    (rank500ShortJetX.asQInterval rank500ShortJetScale).ContainsReal (Real.pi*Real.exp (4*(15/8192))) :=
  FixedIntInterval.mul_containsReal rank500ShortJetScale rank500ShortJetScale_pos _ _ _ _
    (witnessFixedRound_containsReal rank500ShortJetScale_pos
      (witnessPiInterval_containsReal rank500ShortJetScale_pos 2300))
    rank500ShortJetExpFour_sound

private theorem rank500ShortJetQ_sound :
    (rank500ShortJetQ.asQInterval rank500ShortJetScale).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*(15/8192))))) := by
  unfold rank500ShortJetQ
  refine witnessFixedRound_containsReal rank500ShortJetScale_pos
    (witnessExpIntervalLight_containsReal rank500ShortJetScale_pos (by decide) ?_ ?_ ?_)
  · simpa only [Rat.cast_neg] using neg_le_neg rank500ShortJetX_sound.2
  · simpa only [Rat.cast_neg] using neg_le_neg rank500ShortJetX_sound.1
  · have H := Real.exp_bound_div_one_sub_of_interval
      (show 0 ≤ (4:ℝ)*(15/8192) by norm_num) (show (4:ℝ)*(15/8192) < 1 by norm_num)
    have hX : Real.pi*Real.exp (4*(15/8192)) ≤ (4:ℝ) := by
      have h := mul_le_mul Real.pi_lt_d2.le H (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 3.15)
      refine h.trans ?_
      norm_num
    have hpos : 0 ≤ Real.pi*Real.exp (4*(15/8192)) := by positivity
    rw [abs_div, abs_of_nonpos (neg_nonpos.mpr hpos), neg_neg]
    norm_num
    linarith only [hX]

/-- Independently check one retained derivative against its archived Hankel
entry, reserving part of the archive's allowance for the analytic tail. -/
def rank500ShortNegativeJetCheck (k : ℕ) : Bool :=
  witnessGridIntervalCheck ((2:ℤ)^9512)
    (arithmeticWitness500Dyadic.coefficients[767+k]?.getD 0) ((2:ℤ)^3063)
    (witnessShiftedSignedJetInterval rank500ShortJetScale rank500ShortJetX rank500ShortJetQ rank500ShortJetExp k 76)

private theorem rank500_short_negativeJet_add_radii :
    (2:ℝ)^(-7400:ℤ)+(2:ℝ)^3063/(2:ℝ)^9512 ≤ (2:ℝ)^(-6448:ℤ) := by
  have hsmall : (2:ℝ)^(-7400:ℤ) ≤ (2:ℝ)^(-6449:ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by decide)
  have hquot : (2:ℝ)^3063/(2:ℝ)^9512 = (2:ℝ)^(-6449:ℤ) := by
    rw [← zpow_natCast (2:ℝ) 3063, ← zpow_natCast (2:ℝ) 9512,
      ← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  have hdouble : (2:ℝ)^(-6449:ℤ)+(2:ℝ)^(-6449:ℤ) = (2:ℝ)^(-6448:ℤ) := by
    conv_rhs => rw [show (-6448:ℤ) = -6449+1 by decide]
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0), zpow_one, mul_two]
  rw [hquot, ← hdouble]
  exact add_le_add hsmall le_rfl

set_option maxRecDepth 8192 in
theorem rank500ShortNegativeJetCheck_encloses {k : ℕ} (hk : k ≤ 231)
    (hc : rank500ShortNegativeJetCheck k = true) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi (15/8192)) -
      (arithmeticWitness500Dyadic.coefficients[767+k]?.getD 0:ℤ)/(2:ℝ)^9512| ≤
      (2:ℝ)^(-6448:ℤ) := by
  have H := abs_witnessGridIntervalCheck (by positivity : 0 < (2:ℤ)^9512)
    (witnessShiftedSignedJetInterval_containsReal rank500ShortJetScale rank500ShortJetScale_pos
      rank500ShortJetX_sound rank500ShortJetQ_sound rank500ShortJetExp_sound k 76 (by decide)) hc
  rw [abs_sub_comm] at H
  have H' := (abs_sub_le _ _ _).trans (add_le_add (rank500_negativeJet_short_tail_cutoff k hk) H)
  push_cast at H'
  exact H'.trans rank500_short_negativeJet_add_radii

/-- The arithmetic replay can be split into independently checked
contiguous shards; applying this lemma does not repeat those checks. -/
def rank500ShortNegativeJetRange (start count : ℕ) : Bool :=
  (List.range' start count).all rank500ShortNegativeJetCheck

theorem rank500ShortNegativeJetRange_append (start a b : ℕ)
    (ha : rank500ShortNegativeJetRange start a = true)
    (hb : rank500ShortNegativeJetRange (start+a) b = true) :
    rank500ShortNegativeJetRange start (a+b) = true := by
  unfold rank500ShortNegativeJetRange at *
  rw [← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨ha,hb⟩

theorem rank500ShortNegativeJetCheck_of_range (h : rank500ShortNegativeJetRange 0 232 = true)
    {k : ℕ} (hk : k ≤ 231) : rank500ShortNegativeJetCheck k = true := by
  unfold rank500ShortNegativeJetRange at h
  have hm : k ∈ List.range' 0 232 := by
    rw [← List.range_eq_range']
    exact List.mem_range.mpr (by omega)
  exact List.all_eq_true.mp h k hm

#print axioms rank500ShortNegativeJetCheck_encloses

end Nuttall
