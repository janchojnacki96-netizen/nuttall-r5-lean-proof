import Nuttall.SchurFineLogReplay
import Nuttall.SchurCosineNodes
import Nuttall.SchurAngularLattice
import Nuttall.SchurVWindow
import W5.VerifiedIntervalRealSemantics

namespace Nuttall

open W5
open Set

private def schurPoint (q : ℚ) : QInterval := ⟨q,q⟩
private theorem schurPoint_contains (q : ℚ) : (schurPoint q).ContainsReal (q:ℝ) :=
  ⟨le_rfl,le_rfl⟩

private def schurLogBox (n : ℕ) : QInterval :=
  ⟨(schurFineLogUnits n:ℚ)/schurFineLogScale, ((schurFineLogUnits n:ℚ)+1)/schurFineLogScale⟩

private theorem schurLogBox_contains {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 101) :
    (schurLogBox n).ContainsReal (Real.log (n:ℝ)) := by
  simpa only [schurLogBox,QInterval.ContainsReal,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    using schurFineLogUnits_bounds hn hN

def schurLogSqBox (n : ℕ) : QInterval := (schurLogBox n).mul (schurLogBox n)

private theorem schurLogSqBox_contains {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 101) :
    (schurLogSqBox n).ContainsReal ((Real.log (n:ℝ))^2) := by
  simpa only [schurLogSqBox,pow_two] using QInterval.mul_containsReal (schurLogBox_contains hn hN) (schurLogBox_contains hn hN)

def schurInverseLogSqBox (n : ℕ) : QInterval := (schurLogSqBox n).inversePositive

theorem schurInverseLogSqBox_contains {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 101)
    (hl : 0 < (schurLogSqBox n).lo) :
    (schurInverseLogSqBox n).ContainsReal (1/(Real.log (n:ℝ))^2) := by
  simpa only [schurInverseLogSqBox,one_div] using QInterval.inversePositive_containsReal (schurLogSqBox_contains hn hN) hl

private def schurCosineBox (j N : ℕ) : QInterval :=
  ⟨schurCosineNode j N-1/2^60,schurCosineNode j N+1/2^60⟩

private theorem schurCosineBox_contains {j N : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    (schurCosineBox j N).ContainsReal ((1+Real.cos (schurAngle N j))/2) := by
  have H := abs_le.mp (abs_schurCosineNode_error hN hj)
  simp only [schurCosineBox,QInterval.ContainsReal,Rat.cast_sub,Rat.cast_add,Rat.cast_div,
    Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,schurAngle]
  constructor <;> linarith only [H.1,H.2]

/-- Enclosure of the argument of the ordinary Legendre recurrence at a
Chebyshev node on a quarter of the active inverse-square window. -/
def schurNodeArgBox (K part j N n : ℕ) : QInterval :=
  let lo := schurInverseLogSqBox (K+1)
  let hi := schurInverseLogSqBox K
  let t := (schurPoint ((part:ℚ)/4)).add ((schurPoint (1/4)).mul (schurCosineBox j N))
  let v := lo.add ((hi.sub lo).mul t)
  (schurPoint 1).sub ((schurPoint 2).mul ((schurLogSqBox n).mul v))

theorem schurNodeArgBox_contains {K p j N n : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 100)
    (hn : 2 ≤ n) (hn' : n ≤ K) (hN : 0 < N) (hj : j ≤ N)
    (hlogs : 0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo) :
    let a := schurVQuarter (schurVLow K) (schurVHigh K) p
    let b := schurVQuarter (schurVLow K) (schurVHigh K) (p+1)
    let v := (a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)
    (schurNodeArgBox K p j N n).ContainsReal (1-2*((Real.log (n:ℝ))^2*v)) := by
  intro a b v
  have hlo : (schurInverseLogSqBox (K+1)).ContainsReal (schurVLow K) := by
    simpa only [schurVLow,Nat.cast_add,Nat.cast_one] using
      schurInverseLogSqBox_contains (by omega : 2 ≤ K+1) (by omega : K+1 ≤ 101) hlogs.2
  have hhi : (schurInverseLogSqBox K).ContainsReal (schurVHigh K) :=
    schurInverseLogSqBox_contains hK (by omega) hlogs.1
  have hc := schurCosineBox_contains hN hj
  have ht := QInterval.add_containsReal (schurPoint_contains ((p:ℚ)/4))
    (QInterval.mul_containsReal (schurPoint_contains (1/4)) hc)
  have hv := QInterval.add_containsReal hlo
    (QInterval.mul_containsReal (QInterval.sub_containsReal hhi hlo) ht)
  have hEq : schurVLow K+(schurVHigh K-schurVLow K)*
      ((((p:ℚ)/4:ℚ):ℝ)+((1/4:ℚ):ℝ)*((1+Real.cos (schurAngle N j))/2)) = v := by
    dsimp [a,b,v,schurVQuarter]
    push_cast
    ring
  rw [hEq] at hv
  have hout := QInterval.sub_containsReal (schurPoint_contains 1)
    (QInterval.mul_containsReal (schurPoint_contains 2)
      (QInterval.mul_containsReal (schurLogSqBox_contains hn (by omega)) hv))
  simpa only [schurNodeArgBox,Rat.cast_one,Rat.cast_ofNat] using hout

#print axioms schurNodeArgBox_contains

end Nuttall
