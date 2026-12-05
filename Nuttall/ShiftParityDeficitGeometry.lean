import Nuttall.ThetaKnot

namespace Nuttall

/-- Refined minimum dimension for one finite deficit bucket. The left
endpoint controls the rank and the right endpoint controls the deficit. -/
def parityBucketMinimumDimension (R high : ℕ) : ℕ :=
  max (R-1) (2*R-2-high)

/-- The shifted form uses the actual polynomial degree and the deficit
of each leading minor, not the rank alone. -/
theorem parityDeficit_dimensionalBounds {R r p k : ℕ} (hR : 1 ≤ R) (hRr : R ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) :
    let M := 2*r-p+k-2
    let h := 2*r-p-k
    2*(k-1) ≤ M ∧ M-2*(k-1) = h ∧ R ≤ M+1 ∧ 2*R-2 ≤ M+h := by
  dsimp only
  omega

theorem parityBucketMinimumDimension_le {R r p k high : ℕ} (hR : 1 ≤ R) (hRr : R ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hh : 2*r-p-k ≤ high) :
    parityBucketMinimumDimension R high ≤ 2*r-p+k-2 := by
  obtain ⟨_,_,hlo,hsum⟩ := parityDeficit_dimensionalBounds hR hRr hk hkp hpr
  unfold parityBucketMinimumDimension
  exact max_le (by omega) (by omega)

theorem parityDeficit_eq_zero_iff {r p k : ℕ} (hkp : k ≤ p) (hpr : p ≤ r) :
    2*r-p-k = 0 ↔ p = r ∧ k = r := by omega

/-- Below the final leading minor at a knot the deficit is positive,
so the zero-deficit Schur test is needed only off the knots. -/
theorem parityDeficit_pos_of_before_knot_final {r p k : ℕ} (hkp : k ≤ p) (hpr : p ≤ r)
    (h : k < 2*r-p) : 1 ≤ 2*r-p-k := by omega

/-- Three exact buckets, the following bounded bucket and its coarse
suffix form a disjoint cover of all deficits at or above the start. -/
theorem parityDeficit_bucket_cover {base h : ℕ} (hh : base ≤ h) :
    h = base ∨ h = base+1 ∨ h = base+2 ∨
      (base+3 ≤ h ∧ h < base+12) ∨ base+12 ≤ h := by omega

#print axioms parityBucketMinimumDimension_le
#print axioms parityDeficit_bucket_cover

end Nuttall
