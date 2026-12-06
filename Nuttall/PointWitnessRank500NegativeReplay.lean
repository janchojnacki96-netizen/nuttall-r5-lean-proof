import Nuttall.PointWitnessNegativeJetShiftedRetained
import Nuttall.PointWitnessRank500DyadicData
import Nuttall.WitnessGridIntervalCheck
import Nuttall.WitnessPiInterval
import Nuttall.WitnessExpIntervalLight
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

open W5

private def rank500JetScale : ℤ := (2:ℤ)^10752
private def rank500JetPoint : ℚ := 15/8192
private def rank500JetPi : FixedIntInterval :=
  witnessFixedRound rank500JetScale (witnessPiInterval rank500JetScale 2750)

private def rank500JetExp : FixedIntInterval :=
  witnessFixedRound rank500JetScale
    (witnessExpIntervalLight rank500JetScale 1500 0 rank500JetPoint rank500JetPoint)

private def rank500JetExpFour : FixedIntInterval :=
  witnessFixedRound rank500JetScale
    (witnessExpIntervalLight rank500JetScale 1500 0 (4*rank500JetPoint) (4*rank500JetPoint))

private def rank500JetX : FixedIntInterval := rank500JetPi.mul rank500JetScale rank500JetExpFour

private def rank500JetQ : FixedIntInterval :=
  let X := rank500JetX.asQInterval rank500JetScale
  witnessFixedRound rank500JetScale (witnessExpIntervalLight rank500JetScale 1500 2 (-X.hi) (-X.lo))

private theorem rank500JetScale_pos : 0 < rank500JetScale := by
  unfold rank500JetScale
  positivity

private theorem rank500JetExp_sound :
    (rank500JetExp.asQInterval rank500JetScale).ContainsReal (Real.exp (15/8192)) := by
  unfold rank500JetExp
  refine witnessFixedRound_containsReal rank500JetScale_pos
    (witnessExpIntervalLight_containsReal rank500JetScale_pos (by decide) ?_ ?_ ?_)
  all_goals norm_num [rank500JetPoint, abs_of_nonneg]

private theorem rank500JetExpFour_sound :
    (rank500JetExpFour.asQInterval rank500JetScale).ContainsReal (Real.exp (4*(15/8192))) := by
  unfold rank500JetExpFour
  refine witnessFixedRound_containsReal rank500JetScale_pos
    (witnessExpIntervalLight_containsReal rank500JetScale_pos (by decide) ?_ ?_ ?_)
  all_goals norm_num [rank500JetPoint, abs_of_nonneg]

private theorem rank500JetX_sound :
    (rank500JetX.asQInterval rank500JetScale).ContainsReal (Real.pi*Real.exp (4*(15/8192))) :=
  FixedIntInterval.mul_containsReal rank500JetScale rank500JetScale_pos _ _ _ _
    (witnessFixedRound_containsReal rank500JetScale_pos
      (witnessPiInterval_containsReal rank500JetScale_pos 2750))
    rank500JetExpFour_sound

private theorem rank500JetQ_sound :
    (rank500JetQ.asQInterval rank500JetScale).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*(15/8192))))) := by
  unfold rank500JetQ
  refine witnessFixedRound_containsReal rank500JetScale_pos
    (witnessExpIntervalLight_containsReal rank500JetScale_pos (by decide) ?_ ?_ ?_)
  · simpa only [Rat.cast_neg] using neg_le_neg rank500JetX_sound.2
  · simpa only [Rat.cast_neg] using neg_le_neg rank500JetX_sound.1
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
def rank500NegativeJetCheck (k : ℕ) : Bool :=
  witnessGridIntervalCheck ((2:ℤ)^9512)
    (arithmeticWitness500Dyadic.coefficients[767+k]?.getD 0) ((2:ℤ)^3063)
    (witnessShiftedSignedJetInterval rank500JetScale rank500JetX rank500JetQ rank500JetExp k 221)

private theorem rank500_negativeJet_add_radii :
    (2:ℝ)^(-9000:ℤ)+(2:ℝ)^3063/(2:ℝ)^9512 ≤ (2:ℝ)^(-6448:ℤ) := by
  have hsmall : (2:ℝ)^(-9000:ℤ) ≤ (2:ℝ)^(-6449:ℤ) :=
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
theorem rank500NegativeJetCheck_encloses {k : ℕ} (hk : k ≤ 231)
    (hc : rank500NegativeJetCheck k = true) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi (15/8192)) -
      (arithmeticWitness500Dyadic.coefficients[767+k]?.getD 0:ℤ)/(2:ℝ)^9512| ≤
      (2:ℝ)^(-6448:ℤ) := by
  have H := abs_witnessGridIntervalCheck (by positivity : 0 < (2:ℤ)^9512)
    (witnessShiftedSignedJetInterval_containsReal rank500JetScale rank500JetScale_pos
      rank500JetX_sound rank500JetQ_sound rank500JetExp_sound k 221 (by decide)) hc
  rw [abs_sub_comm] at H
  have H' := (abs_sub_le _ _ _).trans (add_le_add (rank500_negativeJet_tail_cutoff k hk) H)
  push_cast at H'
  exact H'.trans rank500_negativeJet_add_radii

/-- The arithmetic replay can be split into independently checked
contiguous shards; applying this lemma does not repeat those checks. -/
def rank500NegativeJetRange (start count : ℕ) : Bool :=
  (List.range' start count).all rank500NegativeJetCheck

theorem rank500NegativeJetRange_append (start a b : ℕ)
    (ha : rank500NegativeJetRange start a = true)
    (hb : rank500NegativeJetRange (start+a) b = true) :
    rank500NegativeJetRange start (a+b) = true := by
  unfold rank500NegativeJetRange at *
  rw [← List.range'_append_1, List.all_append, Bool.and_eq_true]
  exact ⟨ha,hb⟩

theorem rank500NegativeJetCheck_of_range (h : rank500NegativeJetRange 0 232 = true)
    {k : ℕ} (hk : k ≤ 231) : rank500NegativeJetCheck k = true := by
  unfold rank500NegativeJetRange at h
  have hm : k ∈ List.range' 0 232 := by
    rw [← List.range_eq_range']
    exact List.mem_range.mpr (by omega)
  exact List.all_eq_true.mp h k hm

#print axioms rank500NegativeJetCheck_encloses

end Nuttall
