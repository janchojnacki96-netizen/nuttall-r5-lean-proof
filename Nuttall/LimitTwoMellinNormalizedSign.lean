import Nuttall.LimitTwoMellinRelativeCriticalError

/-! Arithmetic combination of the three certified relative error
bounds in the final cosine sign comparison. -/
namespace Nuttall.LimitTwo

open Complex Set Filter
open scoped Topology BigOperators

/-- The true principal amplitude, before its cosine sign. -/
noncomputable def mellinPrincipalRealAmplitude (q n : ℕ) (t : ℝ) (w : ℂ) : ℝ :=
  let a := criticalWindowRadius q
  let x := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
  (‖mellinGaussianCoefficient‖/Real.pi)*Real.sqrt (a:ℝ)*‖mellinSaddleFactor q t x w‖

/-- The true reference factor cannot vanish at the upper saddle
under the same physical RR hypothesis used in all estimates. -/
theorem eventually_mellinSaddleFactor_norm_pos_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ x : ℝ, ∀ w : ℂ,
          0<‖mellinSaddleFactor q t x w‖ := by
  filter_upwards [eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR T
    mellinSaddleHeight 1 mellinSaddleHeight_pos zero_lt_one]
    with q HQ r hr hRR t ht x w
  have H := HQ r hr hRR t ht
  rw [norm_mellinSaddleFactor]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le H)

/-- Combine a 1/8 normalized principal error with a 1/8 sum of
competitors and a 1/8 physical remainder. No relative information
about the principal cosine near zero is needed. -/
theorem criticalFamily_cosine_error_lt_one_from_components
    {q n : ℕ} {t cutoff : ℝ} {w : ℂ} {S : Finset ℕ}
    (hn : n∈S) (ha : 0<criticalWindowRadius q)
    (hK : 0<‖mellinSaddleFactor q t
      (mellinModePhaseCoordinate (criticalWindowRadius q) ((n:ℝ)^2*Real.pi) t) w‖)
    (hMode : |mellinNearCosineResidual q n t cutoff w|≤‖mellinGaussianCoefficient‖/4)
    (hNeighbor : (∑ m∈S.erase n, |maskedNearThetaMode (Finset.range (q+1)) q
      (criticalWindowRadius q) m t cutoff|)≤mellinPrincipalRealAmplitude q n t w/8)
    (hRem : |criticalFamily (2*q) q (criticalWindowRadius q) t -
      (∑ m∈S, maskedNearThetaMode (Finset.range (q+1)) q (criticalWindowRadius q) m t cutoff)|≤
        mellinPrincipalRealAmplitude q n t w/8) :
    0<mellinPrincipalRealAmplitude q n t w ∧
      |criticalFamily (2*q) q (criticalWindowRadius q) t/mellinPrincipalRealAmplitude q n t w -
        Real.cos (mellinModeUnwrappedAngle q t
          (mellinModePhaseCoordinate (criticalWindowRadius q) ((n:ℝ)^2*Real.pi) t) w)|<1 := by
  classical
  let a := criticalWindowRadius q
  let x := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
  let K := ‖mellinSaddleFactor q t x w‖
  let G := ‖mellinGaussianCoefficient‖
  let s := Real.sqrt (a:ℝ)
  let A := mellinPrincipalRealAmplitude q n t w
  let θ := mellinModeUnwrappedAngle q t x w
  let g (m : ℕ) := maskedNearThetaMode (Finset.range (q+1)) q a m t cutoff
  let f := criticalFamily (2*q) q a t
  let J := ∑ m∈S.erase n, g m
  have hA0 : A=(G/Real.pi)*s*K := rfl
  have hG : 0<G := norm_pos_iff.mpr mellinGaussianCoefficient_ne_zero
  have hKa : 0<K := hK
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hS : 0<s := Real.sqrt_pos.mpr haR
  have hA : 0<A := by rw [hA0]; positivity [Real.pi_pos]
  have hSS : s*s=(a:ℝ) := by unfold s; simpa [pow_two] using Real.sq_sqrt haR.le
  have E : 2*Real.pi*s/((a:ℝ)*K)=(2*G)/A := by
    rw [hA0,← hSS]
    field_simp [Real.pi_ne_zero,hG.ne',hS.ne',hKa.ne']
  change |(2*Real.pi*s/((a:ℝ)*K))*g n-2*G*Real.cos θ|≤G/4 at hMode
  rw [E] at hMode
  have Hmain : |g n/A-Real.cos θ|≤1/8 := by
    have H := hMode
    rw [show (2*G)/A*g n-2*G*Real.cos θ=(2*G)*(g n/A-Real.cos θ) by ring,
      abs_mul,abs_of_pos (by positivity : 0<2*G)] at H
    by_contra! h
    have J := mul_lt_mul_of_pos_left h (show 0<2*G by positivity)
    linarith only [J,H]
  have Hnear : |J|≤A/8 := (Finset.abs_sum_le_sum_abs ..).trans hNeighbor
  have Hrem : |f-(g n+J)|≤A/8 := by
    have HS : (∑ m∈S, g m)=g n+J := by
      rw [← Finset.add_sum_erase _ _ hn]
    change |f-(∑ m∈S, g m)|≤A/8 at hRem
    rwa [HS] at hRem
  have Hsum : |f-g n|≤A/4 := by
    have E' : f-g n=(f-(g n+J))+J := by ring
    rw [E']
    exact (abs_add_le ..).trans (by linarith only [Hrem,Hnear])
  refine ⟨hA,?_⟩
  change |f/A-Real.cos θ|<1
  rw [show f/A-Real.cos θ=(f-g n)/A+(g n/A-Real.cos θ) by ring]
  apply (abs_add_le ..).trans_lt
  rw [abs_div,abs_of_pos hA]
  have J' : |f-g n|/A≤1/4 := (div_le_iff₀ hA).2 (by linarith only [Hsum])
  linarith only [J',Hmain]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.criticalFamily_cosine_error_lt_one_from_components
