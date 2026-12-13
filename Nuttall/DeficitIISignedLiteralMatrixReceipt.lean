import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIIFirstModeMomentTransport
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open scoped NNReal

noncomputable section

/-- Produce the original-line matrix receipt using the signed first-mode
transport and the clipped full-minus-first correction transport. The two
transports start at the same x₀. All geometric inputs are explicit. -/
theorem tempo_literal_matrix_of_signed_transport
    {q : ℕ} (hq : 0 < q) (t : ℝ)
    (hX : 0 < Real.pi * Real.exp (4*t))
    {a b xstar x₀ xmax : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hb : 0 < b) (h₀ : x₀ ≤ xstar) (hmax : xstar ≤ xmax) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0 < ε →
    144 ≤ d →
    128 ≤ d*x₀ →
    ε*(max |a| |x₀|+1) ≤ 2 →
    ContinuousOn χ (Icc (-b) b) →
    χ (-b)=a ∧ χ b=a →
    (∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y) →
    (∀ y ∈ Ioo (-b) b, |deriv χ y| ≤ (L:ℝ)) →
    curvedCut b χ ⊆ Complex.slitPlane →
    (∀ y ∈ Icc (-b) b, χ y+ε^6 ≤ xmax) →
    (∀ u ∈ Icc (-b) b, ∀ v ∈ Icc (-b) b,
      |χ u-χ v| ≤ (L:ℝ)*|u-v|) →
    χ (-b)+ε^6 ≤ xstar → χ b+ε^6 ≤ xstar →
    ∃ hI : ∀ j : ℕ, Integrable (firstModeMonomialDensity q j a b d ε χ),
      TempoLiteralMatrixReceipt q d ε x₀
        (tempoD10Functional q d ε a b χ hI)
        (correctionPoint b xstar ε χ)
        (fun y => ((deriv (correctionX b xstar ε χ) y : ℝ) : ℂ)+I) := by
  intro ε d he hd hguard heM hχ hends hder hSlope hCut hcap hlip hlo hhi
  have hdom : 1 < d*x₀ := lt_of_lt_of_le (by norm_num) hguard
  have hT (j : ℕ) :=
    firstModeMonomial_transport hq hd he hb hdom heM L.coe_nonneg
      hχ hends hder hSlope hCut j
  refine ⟨fun j => (hT j).1, ?_⟩
  exact tempo_literal_matrix_B10 hq t hX (χ := χ) (L := L)
    hb.le h₀ hmax hguard hcap hlip hlo hhi (fun j => (hT j).1)
    (fun j => (hT j).2)

end
end Nuttall.DeficitII
