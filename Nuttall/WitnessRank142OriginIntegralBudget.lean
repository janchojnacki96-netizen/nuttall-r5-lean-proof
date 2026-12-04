import Nuttall.PointWitnessPositiveActualIntegral
import Nuttall.PointWitnessComplexSpatialError
import Nuttall.PointWitnessFourierAnalyticError
import Nuttall.WitnessRank142ComponentBudgets

namespace Nuttall

open MeasureTheory Set

/-- The two analytic errors in the rank-142 origin quadrature, before
the sampled values are folded and replaced by finite integer data. -/
theorem rank142_origin_integral_and_alias (h_even : Function.Even W5.Phi) (s : ℕ) :
    let g := witnessMomentPeriodization 0 256 6 s
    let v := (∫ x in (0:ℝ)..3, g x).re
    |(∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^s/(s.factorial:ℝ))) - v| ≤
      (2:ℝ)^(-84495:ℤ) ∧
    |v - (witnessMomentExactQuadrature 0 256 6 s 32768).re| ≤
      (2:ℝ)^(-4632:ℤ) := by
  dsimp only
  let g := witnessMomentPeriodization 0 256 6 s
  have hp := phiWitnessComplex_even_realAxis_of_phi_even h_even
  have hg : Continuous g := continuous_periodizedWitnessMoment hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
  have hInt : IntervalIntegrable
      (fun x : ℝ => ∑' n : ℤ, witnessComplexMoment 0 256 s ((x+(n:ℝ)*6:ℝ):ℂ))
      volume 0 ((6:ℝ)/2) := hg.intervalIntegrable 0 (6/2)
  have hsp := norm_witnessComplexMoment_halfline_sub_periodized_le hp
    (t:=0) (L:=256) (T:=6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
    hInt
  have ha := norm_witnessMomentPeriodization_quadrature_le hp
    (t:=0) (L:=256) (T:=6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) s
    (N:=32768) (by decide) (by decide) (by decide)
  have hsp' : ‖(∫ x in Ioi (0:ℝ), witnessComplexMoment 0 256 s (x:ℂ)) -
      ∫ x in (0:ℝ)..3, g x‖ ≤ (10:ℝ)^9 * Real.exp 832 * Real.exp (-60000) := by
    norm_num [g, witnessMomentPeriodization] at hsp ⊢
    exact hsp
  have ha' : ‖(∫ x in (0:ℝ)..3, g x) - witnessMomentExactQuadrature 0 256 6 s 32768‖ ≤
      (10:ℝ)^9*Real.exp 832*Real.exp (-Real.pi*32768/24) := by
    norm_num at ha ⊢
    exact ha
  constructor
  · have H := (Complex.abs_re_le_norm _).trans (hsp'.trans rank142_integral_spatial_dyadic)
    simpa only [Complex.sub_re,witnessPositiveMoment_eq_halfline_realPart,zero_add] using H
  · have H := (Complex.abs_re_le_norm _).trans (ha'.trans rank142_alias_dyadic)
    simpa only [Complex.sub_re] using H

#print axioms rank142_origin_integral_and_alias

end Nuttall
