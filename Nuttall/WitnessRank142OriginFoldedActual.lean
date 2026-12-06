import Nuttall.PointWitnessFourierAnalyticError
import Nuttall.WitnessOriginMomentReflection
import Nuttall.WitnessOriginRealQuadrature
import Nuttall.WitnessOriginIdealWeightSymmetry
import Nuttall.WitnessNativeOriginIdealWeight
import Nuttall.WitnessRank142OriginSampleAnalytic
import Nuttall.WitnessRank142OriginTermIdentity

namespace Nuttall

open scoped BigOperators

noncomputable def rank142OriginIdealW (j : ℕ) : ℝ :=
  (radixDFT 32768 (witnessDFTRoot 32768) (packedOddSeed 32768) j).re*(2/Real.pi)

/-- In the actual analytic quadrature, replace the paired periodized
samples by the normalized real finite terms used in native arithmetic. -/
theorem rank142_origin_folded_actual (h_even : Function.Even W5.Phi) (s : ℕ) :
    |(witnessMomentExactQuadrature 0 256 6 s 32768).re -
      ∑ j ∈ Finset.range 16384, rank142OriginFoldedTerm W5.Phi rank142OriginIdealW s j| ≤
      (2:ℝ)^(-3582:ℤ) := by
  let x (j : ℕ) : ℝ := (j:ℝ)*(6/32768)
  let F (j : ℕ) : ℝ := (witnessMomentPeriodization 0 256 6 s (x j)).re
  let G := rank142CentralOriginSample W5.Phi s
  let W := rank142OriginIdealW
  have hx (j : ℕ) : 6*(j:ℝ)/32768 = x j := by dsimp [x]; ring
  have hreal (j : ℕ) : witnessMomentExactSamples 0 256 6 s 32768 j = (F j:ℂ) := by
    change witnessMomentPeriodization 0 256 6 s (6*(j:ℝ)/32768) =
      ((witnessMomentPeriodization 0 256 6 s (x j)).re:ℂ)
    rw [hx]
    simp_rw [witnessMomentPeriodization,witnessComplexMoment_ofReal,← Complex.ofReal_tsum,Complex.ofReal_re]
  have hquad : (witnessMomentExactQuadrature 0 256 6 s 32768).re =
      ∑ j ∈ Finset.range 32768, (3/32768:ℝ)*(1+W j)*F j := by
    unfold witnessMomentExactQuadrature witnessDFTSamples witnessFourierBand
    simp_rw [hreal]
    have H := witnessOrigin_real_quadrature (T:=6) (by norm_num) 16384 (by decide) F
    change _ = _ at H
    simpa only [W,rank142OriginIdealW,
      show (6:ℝ)/(2*((2*16384:ℕ):ℝ))=3/32768 by norm_num] using H
  have hF (j : ℕ) (_hj : 0<j) (hj' : j<16384) :
      F (32768-j) = if s%2=0 then F j else -F j := by
    have Hx : x (32768-j) = 6-x j := by
      dsimp [x]
      rw [Nat.cast_sub (show j≤32768 by omega)]
      push_cast
      ring
    dsimp [F]
    rw [Hx]
    exact witnessOriginMoment_periodized_re_reflect h_even 256 6 (x j) s
  have hW (j : ℕ) (_hj : 0<j) (hj' : j<16384) : W (32768-j) = -W j := by
    dsimp [W,rank142OriginIdealW]
    rw [packedOddDFT_real_reflect (by decide) (by omega : j≤32768),neg_mul]
  have h0 : W 0=0 := by simp [W,rank142OriginIdealW,packedOddDFT_real_zero]
  have hw (j : ℕ) (_hj : j≤16384) : |W j|≤65536 := by
    simpa only [W,rank142OriginIdealW,Nat.cast_ofNat,show (2:ℝ)*32768=65536 by norm_num]
      using witnessNativeOriginIdealWeight_abs_le 32768 j
  have hErrors := rank142_origin_sample_analytic h_even s
  have he (j : ℕ) (hj : j<16384) : |F j-G j|≤4*(228*Real.exp (-59936)) := by
    have hjr : (j:ℝ) ≤ 16384 := by exact_mod_cast hj.le
    have hxr : x j ≤ 3 := by
      dsimp [x]
      linarith only [mul_le_mul_of_nonneg_right hjr (by norm_num : (0:ℝ)≤6/32768)]
    have H := hErrors.1 (x j) (by dsimp [x]; positivity) hxr
    simpa only [F,G,x,rank142CentralOriginSample,witnessMomentPeriodization,
      witnessComplexMoment_ofReal,zero_add,Complex.ofReal_re] using H
  have hN : |F 16384|≤5*(228*Real.exp (-59936)) := by
    have H : x 16384=3 := by norm_num [x]
    simpa only [F,H,witnessMomentPeriodization] using hErrors.2
  have H := rank142_folded_sample_dyadic F G W s hF hW h0 hw he hN
  rw [← hquad] at H
  change |_ - ((3/32768:ℝ)*rank142CentralOriginSample W5.Phi s 0 + _)| ≤ _ at H
  rw [rank142_origin_folded_term_sum W5.Phi W s 16383] at H
  exact H

#print axioms rank142_origin_folded_actual

end Nuttall
