import Nuttall.SraReciprocalDensityNormalization
import Nuttall.SraReciprocalMomentPositivity

namespace Nuttall

open MeasureTheory Set

/-- The probability-density normalization in Appendix C, using its exact
coefficients 8·4^k a_k. This remains conditional on the coefficient
identification and the density theorem for the actual analytic function. -/
theorem shiftedCoeffDet_pos_of_probabilityDensity
    {n r : ℕ} (hn : 0<n) (hnr : n≤r)
    (a : ℤ → ℝ) (hneg : ∀ j<0,a j=0)
    {F f : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (hF₀ : 0<F 0)
    (hf : Measurable f) (hnn : ∀ t,0≤f t) (hzero : ∀ t≤0,f t=0)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) {ε : ℝ} (hε : 0<ε)
    (hL : ∀ s ∈ Ioo (0:ℝ) ε, weightedLaplaceDensity f 0 s=F 0/F s)
    (hCoeff : ∀ k, normalizedDerivZero F k=8*4^k*a (k:ℤ))
    (hTP : ∀ x z : Fin n → ℝ,
      StrictMono x → StrictMono z → (∀ i, z i < x i) →
      0 < (Matrix.of (fun i j => f (x i-z j))).det) :
    0 < (Matrix.of (fun i j : Fin r => a ((n:ℤ)+j.val-i.val))).det := by
  let G : ℝ → ℝ := fun s => (F 0)⁻¹ * F s
  obtain ⟨hGa,hG0,hGL,hGc,hC0⟩ :=
    analyticDensity_normalizeDenominator (fun k : ℕ => a (k:ℤ)) hF hF₀ hL hCoeff
  have hGn : G 0 ≠ 0 := mul_ne_zero (inv_ne_zero hF₀.ne') hF₀.ne'
  exact shiftedCoeffDet_pos_of_analyticDensity hn hnr a hneg
    (div_pos (by norm_num) hF₀) (by norm_num : (0:ℝ)<4) hC0
    (F:=G) hGa hGn hf hnn hzero hi hε hGL hGc hTP

#print axioms shiftedCoeffDet_pos_of_probabilityDensity

end Nuttall
