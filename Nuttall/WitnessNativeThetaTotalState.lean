import Nuttall.WitnessNativeThetaFiniteState
import Nuttall.WitnessNativeThetaDyadicBound
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Nuttall

open W5
open scoped BigOperators

/-- Add one fixed-point unit in both directions. -/
def witnessWidenOne (a : FixedIntInterval) : FixedIntInterval :=
  ⟨a.lo-1,a.hi+1⟩

theorem witnessWidenOne_containsReal (D : ℤ)
    {a : FixedIntInterval} {z δ : ℝ} (hz : (a.asQInterval D).ContainsReal z)
    (hδ : |δ|≤1/(D:ℝ)) :
    ((witnessWidenOne a).asQInterval D).ContainsReal (z+δ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hδ
  simp only [FixedIntInterval.asQInterval,QInterval.ContainsReal,Rat.cast_div,Rat.cast_intCast] at hz
  change ((((a.lo-1:ℤ):ℚ)/(D:ℚ):ℚ):ℝ) ≤ z+δ ∧
    z+δ ≤ ((((a.hi+1:ℤ):ℚ)/(D:ℚ):ℚ):ℝ)
  push_cast only [Rat.cast_div,Rat.cast_intCast,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
    Int.cast_sub,Int.cast_add,Int.cast_one]
  rw [sub_div,add_div]
  exact ⟨by linarith only [hz.1,hl],by linarith only [hz.2,hu]⟩

/-- A finite interval computation plus the certified Gaussian stopping
rule encloses the *full* infinite real theta mass, not merely its
computed partial sum. -/
theorem witnessNativeThetaState_total_containsReal (p k : ℕ)
    {x q : FixedIntInterval} {X : ℝ} (hX : 3≤X)
    (hx : (x.asQInterval ((2:ℤ)^p)).ContainsReal X)
    (hq : (q.asQInterval ((2:ℤ)^p)).ContainsReal (Real.exp (-X)))
    (hs : Summable (fun j : ℕ => witnessThetaMassTerm X (j+1)))
    (hcut : Real.exp (-X*((k+1:ℕ):ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40)) :
    ((witnessWidenOne (witnessNativeThetaState ((2:ℤ)^p) x q k).1).asQInterval
        ((2:ℤ)^p)).ContainsReal
      (∑' j : ℕ, witnessThetaMassTerm X (j+1)) := by
  have H := witnessNativeThetaState_finite_containsReal ((2:ℤ)^p) (by positivity) hx hq k
  have Htail := witness_native_theta_dyadic_cut hX (n:=k+1) (by omega) p hcut
  have HE : (∑' j : ℕ, witnessThetaMassTerm X (k+1+j)) =
      ∑' j : ℕ, witnessThetaMassTerm X (j+k+1) := by
    refine tsum_congr fun j => ?_
    congr 1
    omega
  rw [HE,zpow_neg,zpow_natCast] at Htail
  rw [← hs.sum_add_tsum_nat_add k]
  refine witnessWidenOne_containsReal _ H ?_
  simpa only [Int.cast_pow,Int.cast_ofNat,one_div, Nat.add_assoc] using Htail

#print axioms witnessNativeThetaState_total_containsReal

end Nuttall
