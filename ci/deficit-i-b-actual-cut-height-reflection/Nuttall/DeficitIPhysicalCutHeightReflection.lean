import Nuttall.DeficitIRightStripGlobalGraphEnds

namespace Nuttall.DeficitI.RightStripGlobalGraphEnds

open Set
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripPhase

/-- The two heights give the same real zero of the physical phase, on the
closed completed cut. This is not an equality of complex phases. -/
theorem closedZeroCoordinate_height_reflection_of_nonneg
    {a b u h R lam ε X y : ℝ} (D : PhaseData a b u h R lam ε)
    (hX : a < X)
    (hpos : ∀ t ∈ Icc (-b) b, 0 < boundaryRePhase a b u h R lam ε X t)
    (hy : y ∈ Icc 0 b) :
    closedZeroCoordinate a b u h R lam ε X (-y) =
      closedZeroCoordinate a b u h R lam ε X y := by
  rcases eq_or_lt_of_le hy.1 with hzero | hy0
  · rw [← hzero, neg_zero]
  rcases eq_or_lt_of_le hy.2 with he | hyb
  · subst y
    simp [closedZeroCoordinate]
  have hy' : y ∈ Ioo (-b) b := ⟨by linarith only [D.b_pos, hy0], hyb⟩
  have hm : -y ∈ Ioo (-b) b :=
    ⟨by linarith only [hyb], by linarith only [D.b_pos, hy0]⟩
  rw [closedZeroCoordinate_eq_interior hm, closedZeroCoordinate_eq_interior hy']
  have H := zeroCoordinate_spec D hX hy' (hpos y ⟨hy'.1.le, hy'.2.le⟩)
  symm
  apply (zeroCoordinate_eq_iff D hX hm (hpos (-y) ⟨hm.1.le, hm.2.le⟩) H.1.1).mpr
  rw [boundaryRePhase_height_reflection D (show y ∈ Ioo 0 b from ⟨hy0,hyb⟩)]
  exact H.2

theorem closedZeroCoordinate_height_reflection
    {a b u h R lam ε X y : ℝ} (D : PhaseData a b u h R lam ε)
    (hX : a < X)
    (hpos : ∀ t ∈ Icc (-b) b, 0 < boundaryRePhase a b u h R lam ε X t)
    (hy : y ∈ Icc (-b) b) :
    closedZeroCoordinate a b u h R lam ε X (-y) =
      closedZeroCoordinate a b u h R lam ε X y := by
  by_cases h0 : 0 ≤ y
  · exact closedZeroCoordinate_height_reflection_of_nonneg D hX hpos ⟨h0,hy.2⟩
  · have H : -y ∈ Icc 0 b := ⟨by linarith only [lt_of_not_ge h0], by linarith only [hy.1]⟩
    simpa only [neg_neg] using
      (closedZeroCoordinate_height_reflection_of_nonneg D hX hpos H).symm

end Nuttall.DeficitI.RightStripGlobalGraphEnds

#print axioms Nuttall.DeficitI.RightStripGlobalGraphEnds.closedZeroCoordinate_height_reflection
