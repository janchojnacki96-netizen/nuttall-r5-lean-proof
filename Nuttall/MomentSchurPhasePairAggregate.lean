import Nuttall.MomentSchurPhasePairMomentBudget
import Nuttall.MomentSchurPhaseUniformMargin
import Nuttall.MomentSchurPhaseSwapCancellation

namespace Nuttall

open scoped BigOperators

noncomputable def phasePairTailWeight {ι : Type*} (t : Finset ι)
    (γ ε : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ t, 2*(ε i)^2/(γ i)^k

theorem phasePairTailWeight_nonneg {ι : Type*} (t : Finset ι)
    (γ ε : ι → ℝ) (hγ : ∀ i∈t, 0<γ i) (k : ℕ) :
    0≤phasePairTailWeight t γ ε k := by
  apply Finset.sum_nonneg
  intro i hi
  have H := hγ i hi
  positivity

/-- Add all disjoint conjugate pairs, counting both zero tags of each
pair in each tail sum. -/
theorem schurPhase_pairLoss_sum_le {ι : Type*} (t : Finset ι)
    (γ ε Q L : ι → ℝ) {A s : ℝ} (hA : 0≤A) (hs : 0<s)
    (hγ : ∀ i∈t, 0<γ i) (hε : ∀ i∈t, 0≤ε i) (hQ : ∀ i∈t, 0≤Q i)
    (hL : ∀ i∈t, L i≤(ε i/γ i)^2*Q i/6)
    (hVar : ∀ i∈t, Q i≤(4*(A/(γ i)^2)^2+6*(A/(γ i)^2))/s^2) :
    (∑ i∈t, L i) ≤
      (A^2*phasePairTailWeight t γ ε 6+(3/2:ℝ)*A*phasePairTailWeight t γ ε 4)/(3*s^2) := by
  calc
    _ ≤ ∑ i∈t, (A^2*(2*(ε i)^2/(γ i)^6)+(3/2:ℝ)*A*(2*(ε i)^2/(γ i)^4))/(3*s^2) :=
      Finset.sum_le_sum fun i hi => schurPhase_pairLoss_le
        hA (hγ i hi) (hε i hi) hs (hQ i hi) (hL i hi) (hVar i hi)
    _ = _ := by
      simp only [phasePairTailWeight,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]

/-- From checked pair losses and weight-invariant swaps to the strict
uniform margin used before the limiting determinant is taken. -/
theorem finite_schurPhase_pairMean_ge_00696 {α ι : Type*} [DecidableEq ι]
    (S : Finset α) (t : Finset ι) (w : α → ℝ) (d : ι → α → ℝ)
    (angle γ ε Q : ι → ℝ) (swap : ι → α ≃ α)
    (hS : ∀ i∈t, ∀ a, a∈S ↔ swap i a∈S)
    (hw : ∀ i∈t, ∀ a∈S, w (swap i a)=w a)
    (hneg : ∀ i∈t, ∀ a∈S, d i (swap i a) = -d i a)
    (hfix : ∀ i∈t, ∀ j∈t, i≠j → ∀ a∈S, d j (swap i a)=d j a)
    (hw₀ : ∀ a∈S, 0≤w a) (hnorm : ∑ a∈S, w a=1)
    {A : ℝ} (hA₀ : 0≤A) (hA : A≤phaseMomentUpper)
    (hγ : ∀ i∈t, 0<γ i) (hε : ∀ i∈t, 0≤ε i) (hQ : ∀ i∈t, 0≤Q i)
    (h4 : phasePairTailWeight t γ ε 4 ≤ phaseWeightedScaled 4 / phaseT^4)
    (h6 : phasePairTailWeight t γ ε 6 ≤ phaseWeightedScaled 6 / phaseT^6)
    (hL : ∀ i∈t, (∑ a∈S, w a*(angle i*d i a)^2)/2≤(ε i/γ i)^2*Q i/6)
    (hVar : ∀ i∈t, Q i≤(4*(A/(γ i)^2)^2+6*(A/(γ i)^2))/(1-(phaseU/phaseT)^2)^2) :
    (0.0696:ℝ) ≤ ∑ a∈S, w a*Real.cos (∑ i∈t, angle i*d i a) := by
  have hs : (0:ℝ)<1-(phaseU/phaseT)^2 := by norm_num [phaseU,phaseT]
  apply finite_schurPhase_mean_ge_00696 S t w (fun i a => angle i*d i a) hw₀ hnorm
    (finite_phase_cross_zero_of_swaps S t w d angle swap hS hw hneg hfix) hA₀
    (phasePairTailWeight_nonneg t γ ε hγ 4) (phasePairTailWeight_nonneg t γ ε hγ 6)
    hA h4 h6
  rw [Finset.sum_div]
  exact schurPhase_pairLoss_sum_le t γ ε Q _ hA₀ hs hγ hε hQ hL hVar

#print axioms schurPhase_pairLoss_sum_le
#print axioms finite_schurPhase_pairMean_ge_00696

end Nuttall
