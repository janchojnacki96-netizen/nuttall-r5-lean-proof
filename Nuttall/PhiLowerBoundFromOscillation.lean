import Nuttall.AnalyticUpperBound
import Nuttall.LogarithmicOscillationScale
import Nuttall.PhiOscillationObstruction

namespace Nuttall

open Filter
open scoped Topology

/-- The finite-witness version of an eventual lower bound on the
number of strict sign changes of the k-th derivative of Φ. -/
def EventuallyPhiOscillationAtRate (a : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ (n : ℕ) (ts : Fin n → ℝ),
    StrictMono ts ∧ (∀ i, 0 < ts i) ∧ (∀ i, iteratedDeriv k W5.Phi (ts i) ≠ 0) ∧
    a*(k:ℝ)*Real.log (k:ℝ) ≤
      ((List.ofFn (fun i => iteratedDeriv k W5.Phi (ts i))).signVariations : ℝ)

/-- The analytic oscillation rate is the only hypothesis specific to Φ
needed to obtain the corresponding asymptotic integration lower bound. -/
theorem eventually_kernelIntegrationOrder_lower_of_oscillation_rate {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hac : 1 < a*C) (hOsc : EventuallyPhiOscillationAtRate a) :
    ∀ᶠ r : ℕ in atTop,
      (r:ℝ) - C*(r:ℝ)/Real.log (r:ℝ) ≤ ((kernelIntegrationOrder r).toNat : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 hOsc
  filter_upwards [eventually_exists_logarithmic_oscillation_index ha hC hac K] with r hr
  obtain ⟨k, hk, hkr, hk₁, hk₂⟩ := hr
  obtain ⟨n, ts, ht, ht₀, hnz, hvar⟩ := hK k hk
  let m := r-1-k
  have hm : m+k < r := by dsimp [m]; omega
  have hm₁ : (m+1)+k = r := by dsimp [m]; omega
  have hvar' : r < (List.ofFn (fun i => iteratedDeriv k W5.Phi (ts i))).signVariations := by
    exact_mod_cast hk₂.trans_le hvar
  have hnat := kernelIntegrationOrder_succ_le_of_phi_oscillation hm ts ht ht₀ hnz
    (hm.trans hvar')
  obtain ⟨level, hlevel, _⟩ := kernelIntegrationOrder_attained r
  rw [hlevel] at hnat ⊢
  have hle : m+1 ≤ level := by exact_mod_cast hnat
  have hreal : ((m+1:ℕ):ℝ)+(k:ℝ) = (r:ℝ) := by exact_mod_cast hm₁
  have hle' : ((m+1:ℕ):ℝ) ≤ (level:ℝ) := by exact_mod_cast hle
  change (r:ℝ) - C*(r:ℝ)/Real.log (r:ℝ) ≤ (level:ℝ)
  linarith only [hreal, hle', hk₁]

/-- Theorem 3.1 follows from the finite-witness form of the analytic
oscillation estimate in Lemma 3.2. -/
theorem eventually_kernelIntegrationOrder_lower_of_phi_oscillations
    (hOsc : ∀ a : ℝ, 0 < a → a < 2/Real.pi^2 → EventuallyPhiOscillationAtRate a)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (r:ℝ) - (Real.pi^2/2+ε)*(r:ℝ)/Real.log (r:ℝ) ≤
        ((kernelIntegrationOrder r).toNat : ℝ) := by
  let C := Real.pi^2/2+ε
  let β := 2/Real.pi^2
  have hpi : 0 < Real.pi^2 := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hβ : 1/C < β := by
    apply (div_lt_iff₀ hC).2
    dsimp [C, β]
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hpi).2 (by linarith)
  let a := (1/C+β)/2
  have ha : 0 < a := by dsimp [a, β]; positivity
  have haβ : a < β := by dsimp [a]; linarith
  have haC : 1 < a*C := (div_lt_iff₀ hC).1 (by dsimp [a]; linarith)
  exact eventually_kernelIntegrationOrder_lower_of_oscillation_rate ha hC haC
    (hOsc a ha haβ)

#print axioms eventually_kernelIntegrationOrder_lower_of_phi_oscillations

end Nuttall
