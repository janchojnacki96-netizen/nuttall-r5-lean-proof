import Nuttall.WitnessNativeNodeAccumulator

namespace Nuttall

/-- Linear-time accumulation for all orders of one parity. The carry
is the next fixed-point value, so earlier quotients are never recomputed. -/
def witnessNativePropagatePrefix (num den seed : ℤ) (odd n : ℕ) : Array ℤ :=
  ((List.range n).foldl (fun (v, out) (k : ℕ) =>
    (v*num^2/(den^2*(2*(k:ℤ)+(odd:ℤ)+1)*(2*(k:ℤ)+(odd:ℤ)+2)),
      out.push v)) (seed,#[])).2

private theorem witnessNativePropagate_fold (num den seed : ℤ) (odd n : ℕ) :
    (List.range n).foldl (fun (v, out) (k : ℕ) =>
      (v*num^2/(den^2*(2*(k:ℤ)+(odd:ℤ)+1)*(2*(k:ℤ)+(odd:ℤ)+2)),
        out.push v)) (seed,#[]) =
      (witnessNativePropagate num den seed odd n,
        ((List.range n).map (witnessNativePropagate num den seed odd)).toArray) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp [witnessNativePropagate,List.map_append]

theorem witnessNativePropagatePrefix_eq (num den seed : ℤ) (odd n : ℕ) :
    witnessNativePropagatePrefix num den seed odd n =
      ((List.range n).map (witnessNativePropagate num den seed odd)).toArray :=
  congrArg Prod.snd (witnessNativePropagate_fold num den seed odd n)

#print axioms witnessNativePropagatePrefix_eq

end Nuttall
