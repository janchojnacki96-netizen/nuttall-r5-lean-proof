import Nuttall.SchurNodeArguments
import Nuttall.SchurCosineNodes
import Nuttall.SchurNodeFixedReplay
import Nuttall.SchurNodeGeometry
import Nuttall.SchurFineWeights
import Nuttall.SchurSignedPolynomial

namespace Nuttall

open W5 Polynomial
open scoped BigOperators Polynomial

private def schurWeightBox (Q n : ℕ) : QInterval :=
  let a := schurFineWeight Q n
  ⟨(a:ℚ)/Q,((a:ℚ)+1)/Q⟩

private theorem schurWeightBox_contains {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) :
    (schurWeightBox Q n).ContainsReal (Real.sqrt (n:ℝ))⁻¹ := by
  simpa only [schurWeightBox,QInterval.ContainsReal,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    using schurFineWeight_bounds hQ hn

private def schurNodeTermBox (Q l n : ℕ) (I : QInterval) : QInterval :=
  (schurWeightBox Q n).mul (schurNodeLegendreBox Q l I)

private def schurNodeSumBox (Q l K p j N : ℕ) : QInterval :=
  let B (n : ℕ) := schurNodeTermBox Q l n (schurNodeArgBox K p j N n)
  ⟨∑ n ∈ Finset.Icc 2 K, (B n).lo,∑ n ∈ Finset.Icc 2 K, (B n).hi⟩

private def schurNodeChecked (Q l K p j N : ℕ) : Bool :=
  (List.range' 2 (K-1)).all fun n =>
    (legendreFixedWalkChecked (Q:ℤ) (schurNodeFixedArg Q (schurNodeArgBox K p j N n)) l).2

private theorem schurNodeSumBox_contains {Q l K p j N : ℕ} (hQ : 0 < Q)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4) (hN : 0 < N) (hj : j ≤ N)
    (hlogs : 0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo)
    (hcheck : schurNodeChecked Q l K p j N = true) :
    let a := schurVQuarter (schurVLow K) (schurVHigh K) p
    let b := schurVQuarter (schurVLow K) (schurVHigh K) (p+1)
    let v := (a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)
    (schurNodeSumBox Q l K p j N).ContainsReal ((schurSignedPolynomial l K).eval v) := by
  intro a b v
  have he : (schurSignedPolynomial l K).eval v =
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ * aeval ((Real.log (n:ℝ))^2*v) (shiftedLegendre l) := by
    unfold schurSignedPolynomial
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [eval_mul,eval_C,eval_comp,eval_X,eval_pow,eval_map,aeval_def]
    rfl
  have H (n : ℕ) (hn : n ∈ Finset.Icc 2 K) :
      (schurNodeTermBox Q l n (schurNodeArgBox K p j N n)).ContainsReal
       ((Real.sqrt (n:ℝ))⁻¹ * aeval ((Real.log (n:ℝ))^2*v) (shiftedLegendre l)) := by
    obtain ⟨hn₀,hnK⟩ := Finset.mem_Icc.mp hn
    have hc := List.all_eq_true.mp hcheck n (by rw [List.mem_range'_1]; omega)
    apply QInterval.mul_containsReal (schurWeightBox_contains hQ (by omega))
    exact schurNodeLegendreBox_contains hQ _ (schurLegendre_square_arg_mem hn₀ hnK
      (schurNode_mem_window (j:=j) (N:=N) hK hp))
      (schurNodeArgBox_contains hK hK' hn₀ hnK hN hj hlogs) hc
  rw [he]
  simp only [schurNodeSumBox, QInterval.ContainsReal,Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun n hn => (H n hn).1),Finset.sum_le_sum (fun n hn => (H n hn).2)⟩

/-- All sample intervals lie in the two claimed rational extrema.
The extrema may be generated externally, but are checked in Lean. -/
def schurNodeExtremaCheck (Q l K p N : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo) &&
    (List.range (N+1)).all fun j =>
      let I := schurNodeSumBox Q l K p j N
      schurNodeChecked Q l K p j N && decide (lo ≤ I.lo ∧ I.hi ≤ hi)

private def pnt (q : ℚ) : QInterval := ⟨q,q⟩

private def schurCommonV (a b : QInterval) (p j N : ℕ) : QInterval :=
  let cos := schurCosineNode j N
  let T : QInterval := ⟨cos-1/2^60,cos+1/2^60⟩
  let t := (pnt ((p:ℚ)/4)).add ((pnt (1/4)).mul T)
  a.add ((b.sub a).mul t)

private def schurArgFromV (v logs : QInterval) : QInterval :=
  (pnt 1).sub ((pnt 2).mul (logs.mul v))

/-- This grouping is a definitional reordering of the arguments. -/
theorem schurArgFromV_eq (K p j N n : ℕ) :
    schurArgFromV (schurCommonV ((schurLogSqBox (K+1)).inversePositive) ((schurLogSqBox K).inversePositive) p j N)
      (schurLogSqBox n) = schurNodeArgBox K p j N n := rfl

private def schurNodeCombined (Q l : ℕ) (logs w : QInterval) (v : QInterval) : QInterval × Bool :=
  let I := schurArgFromV v logs
  let x := schurNodeFixedArg Q I
  let walk := legendreFixedWalkChecked (Q:ℤ) x l
  let center : ℚ := (walk.1.1:ℚ)/Q
  let e := schurNodeLegendreError Q l I
  (w.mul ⟨center-e,center+e⟩,walk.2)

private theorem schurNodeCombined_first (Q l : ℕ) (logs w v : QInterval) :
    (schurNodeCombined Q l logs w v).1 =
      w.mul (schurNodeLegendreBox Q l (schurArgFromV v logs)) := by
  simp only [schurNodeCombined,schurNodeLegendreBox,legendreFixedWalkChecked_value,
    legendreFixedValue]

/-- Use a single common Chebyshev argument interval per node and a
single recurrence walk for each degree and theta term. -/
private def schurNodePair (Q l K p j N : ℕ) : QInterval × Bool :=
  let v := schurCommonV ((schurLogSqBox (K+1)).inversePositive) ((schurLogSqBox K).inversePositive) p j N
  let row : Array (QInterval × Bool) := Array.ofFn fun n : Fin (K+1) =>
    schurNodeCombined Q l (schurLogSqBox n.val) (schurWeightBox Q n.val) v
  let A (n : ℕ) := row[n]?.getD (pnt 0,false)
  (⟨∑ n ∈ Finset.Icc 2 K,(A n).1.lo,∑ n ∈ Finset.Icc 2 K,(A n).1.hi⟩,
    (List.range' 2 (K-1)).all fun n => (A n).2)

private theorem schurNodePair_first (Q l K p j N : ℕ) :
    (schurNodePair Q l K p j N).1 = schurNodeSumBox Q l K p j N := by
  unfold schurNodePair schurNodeSumBox
  dsimp only
  congr 1 <;> apply Finset.sum_congr rfl <;> intro n hn
  all_goals
    have H : n < K+1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2
    rw [Array.getElem?_ofFn, dite_eq_left H, Option.getD_some,
      schurNodeCombined_first, schurArgFromV_eq]
    rfl

private theorem schurNodePair_second (Q l K p j N : ℕ) :
    (schurNodePair Q l K p j N).2 = schurNodeChecked Q l K p j N := by
  unfold schurNodePair schurNodeChecked
  dsimp only
  have he (n : ℕ) (hn : n ∈ List.range' 2 (K-1)) :
      (((Array.ofFn fun i : Fin (K+1) =>
        schurNodeCombined Q l (schurLogSqBox i.val) (schurWeightBox Q i.val)
          (schurCommonV ((schurLogSqBox (K+1)).inversePositive) ((schurLogSqBox K).inversePositive) p j N))[n]?).getD
            (pnt 0,false)).2 =
        (legendreFixedWalkChecked (Q:ℤ) (schurNodeFixedArg Q (schurNodeArgBox K p j N n)) l).2 := by
    have H : n < K+1 := by rw [List.mem_range'_1] at hn; omega
    rw [Array.getElem?_ofFn, dite_eq_left H, Option.getD_some]
    change (legendreFixedWalkChecked (Q:ℤ)
      (schurNodeFixedArg Q (schurArgFromV
        (schurCommonV ((schurLogSqBox (K+1)).inversePositive) ((schurLogSqBox K).inversePositive) p j N)
        (schurLogSqBox n))) l).2 = _
    rw [schurArgFromV_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h n hn => he n hn ▸ h n hn, fun h n hn => (he n hn).symm ▸ h n hn⟩

/-- Exactly the old extrema predicate, with two levels of computation reused. -/
def schurNodeExtremaCheckBatched (Q l K p N : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo) &&
    (List.range (N+1)).all fun j =>
      let I := schurNodePair Q l K p j N
      I.2 && decide (lo ≤ I.1.lo ∧ I.1.hi ≤ hi)

theorem schurNodeExtremaCheckBatched_eq (Q l K p N : ℕ) (lo hi : ℚ) :
    schurNodeExtremaCheckBatched Q l K p N lo hi = schurNodeExtremaCheck Q l K p N lo hi := by
  simp only [schurNodeExtremaCheckBatched,schurNodeExtremaCheck,
    schurNodePair_first,schurNodePair_second]

#print axioms schurNodeExtremaCheckBatched_eq

theorem schurNodeExtrema_sound {Q l K p N : ℕ} {lo hi : ℚ}
    (hQ : 0 < Q) (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4) (hN : 0 < N)
    (hc : schurNodeExtremaCheck Q l K p N lo hi = true) :
    let a := schurVQuarter (schurVLow K) (schurVHigh K) p
    let b := schurVQuarter (schurVLow K) (schurVHigh K) (p+1)
    ∀ j ≤ N, (lo:ℝ) ≤
      (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ∧
      (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ≤ (hi:ℝ) := by
  intro a b j hj
  simp only [schurNodeExtremaCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have H := List.all_eq_true.mp hc.2 j (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  have hc' := schurNodeSumBox_contains hQ hK hK' hp hN hj hc.1 H.1
  exact ⟨(Rat.cast_mono H.2.1).trans hc'.1,hc'.2.trans (Rat.cast_mono H.2.2)⟩

/-- The arithmetic claimed lower bound includes the analytic interpolation
allowance. This predicate can be tested using only integers and rationals. -/
def schurFineLowerCheck (Q l K p q N : ℕ) (lo hi out : ℚ) : Bool :=
  (decide (2 ≤ q ∧ 0 < N ∧ 2*q*l ≤ N ∧
    out ≤ lo-5*(hi-lo)/(8*(q:ℚ)^2-10))) &&
  schurNodeExtremaCheck Q l K p N lo hi

theorem schurFineLowerCheck_sound {Q l K p q N : ℕ} {lo hi out : ℚ}
    (hQ : 0 < Q) (hl : 0 < l) (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4)
    {u : ℝ} (hu : 0 < u)
    (hv : schurV u ∈ Set.Icc (schurVQuarter (schurVLow K) (schurVHigh K) p)
      (schurVQuarter (schurVLow K) (schurVHigh K) (p+1)))
    (hc : schurFineLowerCheck Q l K p q N lo hi out = true) :
    (out:ℝ) ≤ ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
        aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
  simp only [schurFineLowerCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hq,hN,hNn,hlo⟩,hvals⟩ := hc
  have H : (out:ℝ) ≤ ((lo-5*(hi-lo)/(8*(q:ℚ)^2-10):ℚ):ℝ) := Rat.cast_mono hlo
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] at H
  exact H.trans (schurSigned_lower_of_samples hl hq hN hNn hu hv
    (schurV_quarter_order (schurVLow_lt_high hK) hp).2.1
    (schurNodeExtrema_sound hQ hK hK' hp hN hvals))

#print axioms schurNodeExtrema_sound
#print axioms schurFineLowerCheck_sound

end Nuttall
