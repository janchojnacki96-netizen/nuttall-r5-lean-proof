import Init.Data.List.Range

namespace Nuttall

/-- Two consecutive groups of root cells give the exact same Boolean as
their joined interval, irrespective of how a cell is evaluated. -/
theorem legacy_range_all_append (f : Nat → Bool) (start n m : Nat) :
    (List.range' start (n+m)).all f =
      ((List.range' start n).all f && (List.range' (start+n) m).all f) := by
  rw [← List.range'_append_1,List.all_append]

def legacyChunkedRangeCheck (f : Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | start, n::ns => (List.range' start n).all f && legacyChunkedRangeCheck f (start+n) ns

/-- The legacy cell conjunction can also be evaluated in any chosen
sequence of consecutive chunk sizes without weakening the certificate. -/
theorem legacy_range_all_eq_chunked (f : Nat → Bool) (start : Nat) (sizes : List Nat) :
    (List.range' start sizes.sum).all f = legacyChunkedRangeCheck f start sizes := by
  induction sizes generalizing start with
  | nil => rfl
  | cons n ns ih =>
      rw [List.sum_cons,legacy_range_all_append,ih]
      rfl

#print axioms legacy_range_all_eq_chunked

end Nuttall
