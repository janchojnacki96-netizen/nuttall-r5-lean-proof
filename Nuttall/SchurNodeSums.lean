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
