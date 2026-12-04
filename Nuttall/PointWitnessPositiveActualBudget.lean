import Nuttall.PointWitnessPositiveFourierBudget
import Nuttall.PointWitnessPositiveActualIntegral
import Nuttall.PointWitnessFourierRecoveryActual

namespace Nuttall

open MeasureTheory Set

/-- At the rank-142 parameters the only remaining positive-index
analytic obligation is the rounding bound for this exact mesh. -/
theorem witness142_positive_moment_enclosure_of_mesh (s : ℕ) {b : ℝ}
    (hround : |(witnessMomentExactQuadrature 0 256 6 s 32768).re-b| ≤
      Real.exp 832*(2:ℝ)^(-4781:ℤ)) :
    |(∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^s/(s.factorial:ℝ)))-b| ≤
      (2:ℝ)^(-3580:ℤ) := by
  have H := abs_positiveMoment_sub_center_le_paperRadius
    phiWitnessComplex_even_realAxis_direct (t:=0) (L:=256) (T:=6) (A:=832) (b:=b)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) s (N:=32768)
    (by decide) (by decide) (by decide) (by norm_num) (-4781) hround
  rw [witnessPositiveMoment_eq_halfline_realPart] at H
  simp only [zero_add,Nat.cast_ofNat,show (4:ℝ)*6=24 by norm_num] at H
  exact H.trans tighterPositiveWitnessRadius_rank142_le

/-- Analogous conditional analytic enclosure at the rank-500 point. -/
theorem witness500_positive_moment_enclosure_of_mesh (s : ℕ) {b : ℝ}
    (hround : |(witnessMomentExactQuadrature (15/8192) 256 12 s 131072).re-b| ≤
      Real.exp 1600*(2:ℝ)^(-8757:ℤ)) :
    |(∫ u in Ici (0:ℝ), W5.Phi (15/8192+u)*((256*u)^s/(s.factorial:ℝ)))-b| ≤
      (2:ℝ)^(-6448:ℤ) := by
  have H := abs_positiveMoment_sub_center_le_paperRadius
    phiWitnessComplex_even_realAxis_direct (t:=15/8192) (L:=256) (T:=12) (A:=1600) (b:=b)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) s (N:=131072)
    (by decide) (by decide) (by decide) (by norm_num) (-8757) hround
  rw [witnessPositiveMoment_eq_halfline_realPart] at H
  simp only [Nat.cast_ofNat,show (4:ℝ)*12=48 by norm_num] at H
  exact H.trans tighterPositiveWitnessRadius_rank500_le

#print axioms witness142_positive_moment_enclosure_of_mesh
#print axioms witness500_positive_moment_enclosure_of_mesh

end Nuttall
