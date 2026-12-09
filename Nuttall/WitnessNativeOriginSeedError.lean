import Nuttall.WitnessNativeRationalRound
import Mathlib.Tactic.Ring

namespace Nuttall

/-- Two directed integer roundings occur in the initial odd coefficient.
The floor error is propagated by the nonnegative node coordinate; the
final truncation costs one additional grid unit. -/
theorem witnessNativeOriginSeed_error {D den num mass weight : ℤ}
    (hD : 0 < D) (hden : 0 < den) (hnum : 0 ≤ num) {M W eM eW : ℝ}
    (hm : |(mass:ℝ)/(D:ℝ)-M| ≤ eM)
    (hw : |(weight:ℝ)/(D:ℝ)-W| ≤ eW) :
    let x := (num:ℝ)/(den:ℝ)
    let P := |W| *eM+|(mass:ℝ)/(D:ℝ)| *eW
    |((((mass*weight)/D*num).tdiv den:ℤ):ℝ)/(D:ℝ)-M*W*x| ≤
      (1+x)/(D:ℝ)+x*P := by
  let A : ℝ := (mass:ℝ)/(D:ℝ)
  let B : ℝ := (weight:ℝ)/(D:ℝ)
  let x : ℝ := (num:ℝ)/(den:ℝ)
  let f : ℤ := mass*weight/D
  let F : ℝ := (f:ℝ)/(D:ℝ)
  let z : ℝ := ((f*num).tdiv den:ℝ)/(D:ℝ)
  have hD' : (0:ℝ) < (D:ℝ) := by exact_mod_cast hD
  have hx : 0 ≤ x := div_nonneg
    (by exact_mod_cast hnum) (by exact_mod_cast hden.le)
  have hF : |F-A*B| ≤ 1/(D:ℝ) :=
    witnessGrid_ratio_round_error (v:=mass) (a:=weight) hD hD
  have hz : |z-F*x| ≤ 1/(D:ℝ) :=
    witnessGrid_ratio_trunc_error (v:=f) (a:=num) hD hden
  have hP : |A*B-M*W| ≤ |W| *eM+|A| *eW := by
    rw [show A*B-M*W = W*(A-M)+A*(B-W) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
  have hg : |F-M*W| ≤ 1/(D:ℝ)+ (|W| *eM+|A| *eW) :=
    (abs_sub_le F (A*B) (M*W)).trans (add_le_add hF hP)
  change |z-M*W*x| ≤ (1+x)/(D:ℝ)+x*(|W| *eM+|A| *eW)
  calc
    _ ≤ |z-F*x|+|F*x-M*W*x| := abs_sub_le ..
    _ ≤ 1/(D:ℝ)+(1/(D:ℝ)+ (|W| *eM+|A| *eW))*x := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hx]
      exact add_le_add hz (mul_le_mul_of_nonneg_right hg hx)
    _ = _ := by ring

#print axioms witnessNativeOriginSeed_error

end Nuttall
