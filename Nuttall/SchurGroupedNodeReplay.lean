import Nuttall.LegendreFixedWalkTable
import Nuttall.SchurNodeArguments
import Nuttall.SchurNodeFixedReplay
import Nuttall.SchurFineWeights
import Nuttall.SchurCosineNodes
import Nuttall.SchurNodeGeometry
import Nuttall.SchurSignedPolynomial

namespace Nuttall

open W5 Polynomial
open scoped Polynomial

private def intervalPoint (q : ℚ) : QInterval := ⟨q,q⟩

private def nodeV (K p j N : ℕ) : QInterval :=
  let lo := (schurLogSqBox (K+1)).inversePositive
  let hi := (schurLogSqBox K).inversePositive
  let c := schurCosineNode j N
  let T : QInterval := ⟨c-1/2^60,c+1/2^60⟩
  let t := (intervalPoint ((p:ℚ)/4)).add ((intervalPoint (1/4)).mul T)
  lo.add ((hi.sub lo).mul t)

private def nodeArg (v logs : QInterval) : QInterval :=
  (intervalPoint 1).sub ((intervalPoint 2).mul (logs.mul v))

private theorem nodeArg_eq (K p j N n : ℕ) :
    nodeArg (nodeV K p j N) (schurLogSqBox n) = schurNodeArgBox K p j N n := rfl

private structure SchurTermTable where
  input : QInterval
  weight : QInterval
  walk : Array ((ℤ × ℤ) × Bool)

private def schurTermTable (Q L : ℕ) (v : QInterval) (n : ℕ) : SchurTermTable :=
  let input := nodeArg v (schurLogSqBox n)
  let a := schurFineWeight Q n
  let weight : QInterval := ⟨(a:ℚ)/Q,((a:ℚ)+1)/Q⟩
  ⟨input,weight,legendreFixedWalkTable (Q:ℤ) (schurNodeFixedArg Q input) L⟩

private def schurTermAt (Q l : ℕ) (T : SchurTermTable) : QInterval × Bool :=
  let state := (T.walk[l]?).getD ((0,0),false)
  let P := (state.1.1:ℚ)/Q
  let e := schurNodeLegendreError Q l T.input
  (T.weight.mul ⟨P-e,P+e⟩,state.2)

private theorem schurTermAt_eq (Q L l n : ℕ) (hl : l ≤ L) (v : QInterval) :
    schurTermAt Q l (schurTermTable Q L v n) =
      let I := nodeArg v (schurLogSqBox n)
      let a := schurFineWeight Q n
      let w : QInterval := ⟨(a:ℚ)/Q,((a:ℚ)+1)/Q⟩
      (w.mul (schurNodeLegendreBox Q l I),
        (legendreFixedWalkChecked (Q:ℤ) (schurNodeFixedArg Q I) l).2) := by
  simp only [schurTermAt,schurTermTable,legendreFixedWalkTable_get _ _ hl,
    Option.getD_some,schurNodeLegendreBox,legendreFixedWalkChecked_value,legendreFixedValue]

/-- Every checked group uses the same angular grid and builds each prefix
of the Legendre recurrence only once. This changes neither the samples
nor the outward rounding rule. -/
def schurNodeExtremaGroupCheck (Q firstDegree lastDegree K p N : ℕ) (lo hi : ℚ) : Bool :=
  decide (0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo) &&
  (List.range (N+1)).all fun j =>
    let v := nodeV K p j N
    let tables := Array.ofFn fun n : Fin (K+1) => schurTermTable Q lastDegree v n.val
    (List.range' firstDegree (lastDegree+1-firstDegree)).all fun l =>
      let row := tables.map (schurTermAt Q l)
      let t (n : ℕ) := (row[n]?).getD (intervalPoint 0,false)
      let A := ∑ n ∈ Finset.Icc 2 K, (t n).1.lo
      let B := ∑ n ∈ Finset.Icc 2 K, (t n).1.hi
      ((List.range' 2 (K-1)).all fun n => (t n).2) && decide (lo ≤ A ∧ B ≤ hi)


/-- Extract the checked sample enclosure for any one of the group's degrees. -/
theorem schurNodeExtremaGroup_sound {Q firstDegree lastDegree l K p N : ℕ} {lo hi : ℚ}
    (hQ : 0 < Q) (hl₀ : firstDegree ≤ l) (hl₁ : l ≤ lastDegree)
    (hK : 2 ≤ K) (hK' : K ≤ 100) (hp : p < 4) (hN : 0 < N)
    (hc : schurNodeExtremaGroupCheck Q firstDegree lastDegree K p N lo hi = true) :
    let a := schurVQuarter (schurVLow K) (schurVHigh K) p
    let b := schurVQuarter (schurVLow K) (schurVHigh K) (p+1)
    ∀ j ≤ N, (lo:ℝ) ≤
      (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ∧
      (schurSignedPolynomial l K).eval ((a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)) ≤ (hi:ℝ) := by
  intro a b j hj
  let v := (a+b)/2+((b-a)/2)*Real.cos (schurAngle N j)
  let A (n : ℕ) := schurTermAt Q l (schurTermTable Q lastDegree (nodeV K p j N) n)
  simp only [schurNodeExtremaGroupCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have H := List.all_eq_true.mp hc.2 j (List.mem_range.mpr (by omega))
  have hlMem : l ∈ List.range' firstDegree (lastDegree+1-firstDegree) := by
    rw [List.mem_range'_1]
    omega
  have H' := List.all_eq_true.mp H l hlMem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H'
  change (lo:ℝ) ≤ (schurSignedPolynomial l K).eval v ∧ (schurSignedPolynomial l K).eval v ≤ (hi:ℝ)
  rw [show (schurSignedPolynomial l K).eval v =
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹ *
        aeval ((Real.log (n:ℝ))^2*v) (shiftedLegendre l) by
    unfold schurSignedPolynomial
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [eval_mul,eval_C,eval_comp,eval_X,eval_pow,eval_map,aeval_def]
    rfl]
  have Hterm (n : ℕ) (hn : n ∈ Finset.Icc 2 K) :
      (A n).1.ContainsReal ((Real.sqrt (n:ℝ))⁻¹ *
        aeval ((Real.log (n:ℝ))^2*v) (shiftedLegendre l)) := by
    obtain ⟨hlow,hhigh⟩ := Finset.mem_Icc.mp hn
    have Hn := List.all_eq_true.mp H'.1 n (by rw [List.mem_range'_1]; omega)
    have hn' : n < K+1 := Nat.lt_succ_of_le hhigh
    simp only [Array.getElem?_map,Array.getElem?_ofFn,dite_eq_left hn',
      Option.map_some,Option.getD_some] at Hn
    change (A n).2 = true at Hn
    simp only [A,schurTermAt_eq _ _ _ _ hl₁,nodeArg_eq] at Hn ⊢
    apply QInterval.mul_containsReal
    · simpa only [QInterval.ContainsReal,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
        using schurFineWeight_bounds hQ (by omega : 0 < n)
    · exact schurNodeLegendreBox_contains hQ _ (schurLegendre_square_arg_mem hlow hhigh
        (schurNode_mem_window (j:=j) (N:=N) hK hp))
        (schurNodeArgBox_contains hK hK' hlow hhigh hN hj hc.1) Hn
  have hL : lo ≤ ∑ n ∈ Finset.Icc 2 K,(A n).1.lo := by
    refine H'.2.1.trans_eq ?_
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n < K+1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2
    simp only [Array.getElem?_map,Array.getElem?_ofFn,dite_eq_left hn',
      Option.map_some,Option.getD_some,A]
  have hU : (∑ n ∈ Finset.Icc 2 K,(A n).1.hi) ≤ hi := by
    refine le_trans (le_of_eq ?_) H'.2.2
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n < K+1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2
    simp only [Array.getElem?_map,Array.getElem?_ofFn,dite_eq_left hn',
      Option.map_some,Option.getD_some,A]
  have HL := Rat.cast_mono (K := ℝ) hL
  have HU := Rat.cast_mono (K := ℝ) hU
  simp only [Rat.cast_sum] at HL HU
  exact ⟨HL.trans (Finset.sum_le_sum (fun n hn => (Hterm n hn).1)),
    (Finset.sum_le_sum (fun n hn => (Hterm n hn).2)).trans HU⟩

#print axioms schurNodeExtremaGroup_sound

#print axioms schurTermAt_eq

end Nuttall
