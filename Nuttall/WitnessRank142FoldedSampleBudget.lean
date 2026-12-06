import Nuttall.WitnessOriginFoldedSampleError
import Nuttall.WitnessRank142ComponentBudgets

namespace Nuttall

open scoped BigOperators

/-- Substitution of the fixed rank-142 mesh constants into the
folded quadrature inequality. Both contributions fit the discrete budget. -/
theorem rank142_folded_sample_dyadic (F G W : ℕ → ℝ) (s : ℕ)
    (hF : ∀ j, 0<j → j<16384 → F (32768-j) = if s%2=0 then F j else -F j)
    (hW : ∀ j, 0<j → j<16384 → W (32768-j) = -W j) (h0 : W 0=0)
    (hw : ∀ j≤16384, |W j|≤65536)
    (he : ∀ j<16384, |F j-G j|≤4*(228*Real.exp (-59936)))
    (hN : |F 16384|≤5*(228*Real.exp (-59936))) :
    |(∑ j ∈ Finset.range 32768, (3/32768:ℝ)*(1+W j)*F j) -
       ((3/32768:ℝ)*G 0 + ∑ j ∈ Finset.range 16383,
         2*(3/32768:ℝ)*(if s%2=0 then G (j+1) else W (j+1)*G (j+1)))| ≤
      (2:ℝ)^(-3582:ℤ) := by
  let C := (228:ℝ)*Real.exp (-59936)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have H := witnessOrigin_folded_error 16384 (by decide)
    (A:=(3/32768:ℝ)) (B:=65536) (I:=4*C) (J:=5*C)
    (by norm_num) (by norm_num) (by positivity) F G W s hF hW h0 hw he hN
  exact H.trans (rank142_discrete_spatial_dyadic
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0 ≤ 4*C))
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity : 0 ≤ 5*C)))

#print axioms rank142_folded_sample_dyadic

end Nuttall
