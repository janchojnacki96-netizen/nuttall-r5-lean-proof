import Nuttall.CenteredRankRawInterop

namespace Nuttall.CenteredPure.ScoreInterop

open BoxInterop RawInterop
open scoped BigOperators
open private point add neg sub mul ratio sum absUnits weight rows entry weightedRows score
  from Nuttall.CenteredRankPureArithmetic

abbrev SemanticRows := Array (Array SmallShiftInterval.Box)

def semanticWeighted (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (M k n : ℕ) (u d : SmallShiftInterval.Box) : SemanticRows :=
  let P := semanticEntry (R M k d)
  let step := SmallShiftInterval.mul u (SmallShiftInterval.ratio 1 (M+1))
  let diag := (SmallShiftInterval.point 1).add d
  semanticRows k (fun i j =>
    let p := P i j
    let s := (SmallShiftInterval.sum (Finset.range (i+1)) (fun l => P (i-l) j)).add
      (SmallShiftInterval.sum (Finset.range (j+1)) (fun l => P i (j-l)))
    let v := s.sub (SmallShiftInterval.mul diag p)
    multiplyByWideReciprocalSqrt (p.sub (SmallShiftInterval.mul step v)) (n*M.choose i*M.choose j))

def semanticSummed (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (M k K : ℕ) (u : SmallShiftInterval.Box) (d : ℕ → SmallShiftInterval.Box) : SemanticRows :=
  let terms := Array.ofFn fun n : Fin (K+1) => semanticWeighted R M k n.val u (d n.val)
  semanticRows k (fun i j => SmallShiftInterval.sum (Finset.Icc 1 K)
    (fun n => semanticEntry (terms[n]?.getD #[]) i j))

def semanticSignedEntry (S : SemanticRows) (i j : ℕ) : SmallShiftInterval.Box :=
  if j%2=0 then semanticEntry S i j else (semanticEntry S i j).neg

def semanticMarginBox (S : SemanticRows) (i j : ℕ) : SmallShiftInterval.Box :=
  (SmallShiftInterval.mul (SmallShiftInterval.ratio 1 2)
    ((semanticSignedEntry S i j).add (semanticSignedEntry S j i))).sub
      (SmallShiftInterval.point (if i=j then 1 else 0))

/-- The box-valued arithmetic score without the analytic hypotheses
required to interpret it as a valid norm bound. -/
def semanticScore (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (M k K : ℕ) (u : SmallShiftInterval.Box) (d : ℕ → SmallShiftInterval.Box) : ℕ :=
  let S := semanticSummed R M k K u d
  ∑ i : Fin k, ∑ j : Fin k, (SmallShiftInterval.absUnits (semanticMarginBox S i.val j.val))^2

private theorem mapRows_weighted (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (r : ℕ → ℕ → Box → Array (Array Box)) (M k n : ℕ) (u d : Box)
    (hr : ∀ D, mapRows (r M k D) = R M k (box D)) :
    mapRows (weightedRows r M k n u d) = semanticWeighted R M k n (box u) (box d) := by
  unfold weightedRows semanticWeighted
  rw [mapRows_rows]
  simp only [box_weight,box_sub,box_mul,box_ratio,box_add,box_sum,box_point,mapRows_entry,hr]

private def arithmeticSummed (r : ℕ → ℕ → Box → Array (Array Box))
    (M k K : ℕ) (u : Box) (d : ℕ → Box) : Array (Array Box) :=
  let terms := Array.ofFn fun n : Fin (K+1) => weightedRows r M k n.val u (d n.val)
  rows k fun i j => sum (Finset.Icc 1 K) (fun n => entry (terms[n]?.getD #[]) i j)

private theorem mapRows_summed (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (r : ℕ → ℕ → Box → Array (Array Box)) (M k K : ℕ) (u : Box) (d : ℕ → Box)
    (hr : ∀ D, mapRows (r M k D) = R M k (box D)) :
    mapRows (arithmeticSummed r M k K u d) = semanticSummed R M k K (box u) (fun n => box (d n)) := by
  unfold arithmeticSummed semanticSummed
  rw [mapRows_rows]
  apply congrArg (semanticRows k)
  funext i j
  simp only [box_sum,mapRows_entry]
  apply congrArg (SmallShiftInterval.sum (Finset.Icc 1 K))
  funext n
  by_cases hn : n < K+1
  · simp only [Array.getElem?_ofFn,dite_eq_left hn,Option.getD_some,mapRows_weighted R r M k _ _ _ hr]
  · simp [Array.getElem?_ofFn,hn,mapRows]

/-- Every arithmetic score agrees exactly with its box counterpart.
This reduces the analytic integration to identifying the rounded raw
input and proving soundness for the box checker. -/
theorem score_eq (R : ℕ → ℕ → SmallShiftInterval.Box → SemanticRows)
    (r : ℕ → ℕ → Box → Array (Array Box)) (M k K : ℕ) (u : Box) (d : ℕ → Box)
    (hr : ∀ D, mapRows (r M k D) = R M k (box D)) :
    score r M k K u d = semanticScore R M k K (box u) (fun n => box (d n)) := by
  let S := arithmeticSummed r M k K u d
  let sign i j := if j%2=0 then entry S i j else neg (entry S i j)
  change (∑ i : Fin k, ∑ j : Fin k, (absUnits
    (sub (mul (ratio 1 2) (add (sign i.val j.val) (sign j.val i.val)))
         (point (if i.val=j.val then 1 else 0))))^2) = _
  have hs (i j : ℕ) : box (sign i j) = semanticSignedEntry (mapRows S) i j := by
    by_cases hj : j%2=0 <;> simp only [sign,semanticSignedEntry,hj,if_true,if_false,box_neg,mapRows_entry]
  simp only [semanticScore,box_absUnits,box_sub,box_mul,box_ratio,box_add,box_point,hs,
    S,mapRows_summed R r M k K u d hr,semanticMarginBox]

#print axioms score_eq

end Nuttall.CenteredPure.ScoreInterop
