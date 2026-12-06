import Nuttall.WitnessExpIntervalLight

namespace Nuttall

open W5

/-- At scale 2^p, the enclosure [0,1] suffices for exp(-x) once x≥p.
This gives a cheap exact branch for extremely small Gaussian factors. -/
theorem witnessNativeNegativeExp_small {x : ℝ} {p : ℕ} (h : (p:ℝ) ≤ x) :
    ((⟨0,1⟩ : FixedIntInterval).asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-x)) := by
  have E : (2:ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
  have H : (2:ℝ)^p ≤ Real.exp (p:ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) E p
  have H' := H.trans (Real.exp_le_exp.mpr h)
  have hinv := inv_anti₀ (by positivity : 0 < (2:ℝ)^p) H'
  rw [← Real.exp_neg] at hinv
  constructor
  · simpa [FixedIntInterval.asQInterval] using (Real.exp_pos (-x)).le
  · simpa [FixedIntInterval.asQInterval, one_div, Rat.cast_div] using hinv

/-- Directed fixed-point enclosure for a Gaussian factor. The integer
comparison selects the cheap branch only when the entire input box
is beyond the cutoff. Otherwise the verified interval Taylor path is used. -/
def witnessNativeNegativeExp (p n s : ℕ) (I : FixedIntInterval) : FixedIntInterval :=
  let D : ℤ := (2:ℤ)^p
  if (p:ℤ)*D ≤ I.lo then ⟨0,1⟩ else
    let B := I.asQInterval D
    witnessFixedRound D (witnessExpIntervalLight D n s (-B.hi) (-B.lo))

set_option maxHeartbeats 300000 in
theorem witnessNativeNegativeExp_containsReal {p n s : ℕ} (hn : 1 ≤ n)
    {I : FixedIntInterval} {x : ℝ} (hx : 0 ≤ x)
    (hI : (I.asQInterval ((2:ℤ)^p)).ContainsReal x)
    (hlarge : ¬ (p:ℤ)*(2:ℤ)^p ≤ I.lo → x ≤ (2:ℝ)^s) :
    ((witnessNativeNegativeExp p n s I).asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-x)) := by
  let D : ℤ := (2:ℤ)^p
  let B : QInterval := I.asQInterval D
  have hD : 0 < D := by dsimp [D]; positivity
  change ((if (p:ℤ)*D ≤ I.lo then (⟨0,1⟩ : FixedIntInterval) else
    witnessFixedRound D (witnessExpIntervalLight D n s (-B.hi) (-B.lo))).asQInterval D).ContainsReal (Real.exp (-x))
  by_cases h : (p:ℤ)*D ≤ I.lo
  · have hscale : (0:ℝ) < (D:ℝ) := Int.cast_pos.mpr hD
    have H₀ : (((p:ℤ)*D : ℤ):ℝ) ≤ (I.lo:ℝ) := Int.cast_le.mpr h
    have H : (p:ℝ)*(D:ℝ) ≤ (I.lo:ℝ) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using H₀
    have hB : B.ContainsReal x := hI
    have hxlo : (I.lo:ℝ)/(D:ℝ) ≤ x := by
      have P := hB.1
      change ((((I.lo:ℚ)/(D:ℚ)):ℚ):ℝ) ≤ x at P
      simpa only [Rat.cast_div, Rat.cast_intCast] using P
    have hp : (p:ℝ) ≤ x := ((le_div_iff₀ hscale).2 H).trans hxlo
    rw [if_pos h]
    exact witnessNativeNegativeExp_small hp
  · have hB : B.ContainsReal x := hI
    have hlo : (((-B.hi):ℚ):ℝ) ≤ -x := by
      simpa only [Rat.cast_neg] using neg_le_neg hB.2
    have hhi : -x ≤ (((-B.lo):ℚ):ℝ) := by
      simpa only [Rat.cast_neg] using neg_le_neg hB.1
    have hs : (0:ℝ) < (2:ℝ)^s := by positivity
    have hsmall : |(-x)/(2:ℝ)^s| ≤ 1 := by
      rw [abs_div, abs_of_nonpos (neg_nonpos.mpr hx), neg_neg, abs_of_pos hs]
      exact (div_le_one hs).2 (hlarge h)
    have H := witnessFixedRound_containsReal hD
      (witnessExpIntervalLight_containsReal hD (s := s) hn hlo hhi hsmall)
    rw [if_neg h]
    exact H

#print axioms witnessNativeNegativeExp_small
#print axioms witnessNativeNegativeExp_containsReal

end Nuttall
