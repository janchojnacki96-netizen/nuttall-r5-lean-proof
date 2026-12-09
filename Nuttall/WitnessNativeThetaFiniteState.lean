import Nuttall.WitnessNativeThetaPowerState
import Nuttall.WitnessNativeThetaTail

namespace Nuttall

open W5
open scoped BigOperators

/-- Multiply an interval by a nonnegative integer on the same grid. -/
def witnessScaleInt (a : FixedIntInterval) (k : ℕ) : FixedIntInterval :=
  ⟨k*a.lo,k*a.hi⟩

theorem witnessScaleInt_containsReal (D : ℤ)
    {a : FixedIntInterval} {z : ℝ} (hz : (a.asQInterval D).ContainsReal z)
    (k : ℕ) :
    ((witnessScaleInt a k).asQInterval D).ContainsReal ((k:ℝ)*z) := by
  have hL : (a.lo:ℝ)/(D:ℝ) ≤ z := by
    simpa only [FixedIntInterval.asQInterval,QInterval.ContainsReal,
      Rat.cast_div,Rat.cast_intCast] using hz.1
  have hU : z ≤ (a.hi:ℝ)/(D:ℝ) := by
    simpa only [FixedIntInterval.asQInterval,QInterval.ContainsReal,
      Rat.cast_div,Rat.cast_intCast] using hz.2
  have endpoint (x : ℤ) :
      (((((k:ℤ)*x : ℤ):ℚ)/(D:ℚ) : ℚ):ℝ) = (k:ℝ)*((x:ℝ)/(D:ℝ)) := by
    rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Int.cast_mul,
      Int.cast_natCast,mul_div_assoc]
  change (((((k:ℤ)*a.lo:ℤ):ℚ)/(D:ℚ):ℚ):ℝ) ≤ (k:ℝ)*z ∧
    (k:ℝ)*z ≤ (((((k:ℤ)*a.hi:ℤ):ℚ)/(D:ℚ):ℚ):ℝ)
  rw [endpoint,endpoint]
  exact ⟨mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg k)⟩

/-- Evaluate one theta mass term from the interval for X and its
corresponding Gaussian power. Multiplying by the integer square and
subtracting the exact constant do not round. -/
def witnessNativeThetaTerm (D : ℤ) (x v : FixedIntInterval) (n : ℕ) : FixedIntInterval :=
  let w := witnessScaleInt x (n^2)
  let p := (witnessScaleInt w 2).sub ⟨3*D,3*D⟩
  (w.mul D p).mul D v

theorem witnessNativeThetaTerm_containsReal (D : ℤ) (hD : 0 < D)
    {x v : FixedIntInterval} {X : ℝ} (hx : (x.asQInterval D).ContainsReal X)
    (n : ℕ) (hv : (v.asQInterval D).ContainsReal (Real.exp (-X*(n:ℝ)^2))) :
    ((witnessNativeThetaTerm D x v n).asQInterval D).ContainsReal
      (witnessThetaMassTerm X n) := by
  let w := witnessScaleInt x (n^2)
  let p := (witnessScaleInt w 2).sub ⟨3*D,3*D⟩
  have hw : (w.asQInterval D).ContainsReal (X*(n:ℝ)^2) := by
    have H := witnessScaleInt_containsReal D hx (n^2)
    change (w.asQInterval D).ContainsReal (((n^2:ℕ):ℝ)*X) at H
    rw [Nat.cast_pow,mul_comm] at H
    exact H
  have hc : ((⟨3*D,3*D⟩ : FixedIntInterval).asQInterval D).ContainsReal 3 := by
    have H : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp [QInterval.ContainsReal,FixedIntInterval.asQInterval,mul_div_assoc,H]
  have hp : (p.asQInterval D).ContainsReal (2*(X*(n:ℝ)^2)-3) := by
    change (((witnessScaleInt w 2).sub _).asQInterval D).ContainsReal _
    rw [FixedIntInterval.asQInterval_sub]
    exact QInterval.sub_containsReal (by simpa using witnessScaleInt_containsReal D hw 2) hc
  change (((w.mul D p).mul D v).asQInterval D).ContainsReal _
  unfold witnessThetaMassTerm
  exact FixedIntInterval.mul_containsReal D hD _ _ _ _
    (FixedIntInterval.mul_containsReal D hD _ _ _ _ hw hp) (by simpa only [neg_mul] using hv)

/-- The state stores the accumulated mass and the two Gaussian carries.
Each additional term costs a fixed number of interval operations. -/
def witnessNativeThetaState (D : ℤ) (x q : FixedIntInterval) : ℕ →
    FixedIntInterval × (FixedIntInterval × FixedIntInterval)
  | 0 => (⟨0,0⟩,witnessThetaPowerState D q 0)
  | k+1 =>
      let (s,v,u) := witnessNativeThetaState D x q k
      let z := q.mul D q
      (s.add (witnessNativeThetaTerm D x v (k+1)),v.mul D u,u.mul D z)

theorem witnessNativeThetaState_powers (D : ℤ) (x q : FixedIntInterval) (k : ℕ) :
    (witnessNativeThetaState D x q k).2 = witnessThetaPowerState D q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (((witnessNativeThetaState D x q k).2.1).mul D
        (witnessNativeThetaState D x q k).2.2,
        ((witnessNativeThetaState D x q k).2.2).mul D (q.mul D q)) = _
    rw [ih]
    rfl

theorem witnessNativeThetaState_finite_containsReal (D : ℤ) (hD : 0 < D)
    {x q : FixedIntInterval} {X : ℝ} (hx : (x.asQInterval D).ContainsReal X)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-X))) (k : ℕ) :
    (((witnessNativeThetaState D x q k).1).asQInterval D).ContainsReal
      (∑ j ∈ Finset.range k, witnessThetaMassTerm X (j+1)) := by
  induction k with
  | zero => simp [witnessNativeThetaState,FixedIntInterval.asQInterval,QInterval.ContainsReal]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change (((witnessNativeThetaState D x q k).1.add
      (witnessNativeThetaTerm D x (witnessNativeThetaState D x q k).2.1
        (k+1))).asQInterval D).ContainsReal _
    rw [FixedIntInterval.asQInterval_add,witnessNativeThetaState_powers]
    apply QInterval.add_containsReal ih
    exact witnessNativeThetaTerm_containsReal D hD hx (k+1)
      (witnessThetaPowerState_contains_gaussian D hD hq k)

#print axioms witnessNativeThetaState_finite_containsReal

end Nuttall
