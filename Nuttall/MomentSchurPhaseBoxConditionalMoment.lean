import Nuttall.MomentSchurPhaseBoxLaw
import Nuttall.MomentSchurPhaseBoxCorrelation
import Nuttall.MomentSchurPhasePairMomentBudget

namespace Nuttall

open scoped BigOperators

theorem phaseBoxGeometricLaw_product_eq {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (K : ℕ) (u : ι → Fin (K+1)) :
    phaseProductWeight (fun i => phaseBoxGeometricLaw (q i)) u =
      (∏ i, (q i)^(u i).val)/(∏ i, phaseBoxGeometricNorm (q i) K) := by
  simp only [phaseProductWeight,phaseBoxGeometricLaw,Finset.prod_div_distrib]

/-- Under the actual finite-box law, the conditional second-moment
bound follows by antitone product correlation. The event-mass factor
is displayed explicitly rather than dividing before it is known positive. -/
theorem schurPhaseBox_conditionalMoment_le {n m L K : ℕ} (hn : n≤L+1)
    (r : ℕ) (a b : Fin m) (q : Fin n × Fin m → ℝ)
    (hq₀ : ∀ p, 0≤q p) (hq₁ : ∀ p, q p<1) :
    let E (u : Fin n × Fin m → Fin (K+1)) :=
      if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
        then (1:ℝ) else 0
    let Z (u : Fin n × Fin m → Fin (K+1)) := schurPhaseBoxTotal a b u
    let p (i : Fin n × Fin m) := @phaseBoxGeometricLaw (q i) K
    let w (u : Fin n × Fin m → Fin (K+1)) := phaseProductWeight p u
    ∑ u, w u*((Z u^2+2*Z u)*E u) ≤
      (∑ u, w u*E u)*(∑ u, w u*(Z u^2+2*Z u)) := by
  classical
  dsimp only
  let p (i : Fin n × Fin m) := @phaseBoxGeometricLaw (q i) K
  let E (u : Fin n × Fin m → Fin (K+1)) :=
    if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
      then (1:ℝ) else 0
  let F (u : Fin n × Fin m → Fin (K+1)) :=
    (schurPhaseBoxTotal a b u)^2+2*schurPhaseBoxTotal a b u
  have H := schur_product_antitone_covariance (ι:=Fin n × Fin m) (κ:=Fin (K+1))
    p (fun i u => phaseBoxGeometricLaw_nonneg (hq₀ i) u) F E
    (by
      intro u v huv
      have H := schurPhaseBoxTotal_mono (K:=K) a b huv
      have H₀ := schurPhaseBoxTotal_nonneg a b u
      exact add_le_add (pow_le_pow_left₀ H₀ H 2) (mul_le_mul_of_nonneg_left H (by norm_num)))
    (by intro u; dsimp [F]; have H := schurPhaseBoxTotal_nonneg a b u; positivity)
    ((schurGrowth_rectangleEvent_antitone hn r).comp_monotone
      (schurPhaseBoxMatrix_mono n m K))
    (by intro u; dsimp [E]; split_ifs <;> norm_num)
  change (∑ u : Fin n × Fin m → Fin (K+1), phaseProductWeight p u) *
    (∑ u, phaseProductWeight p u*(F u*E u)) ≤
    (∑ u, phaseProductWeight p u*F u)*(∑ u, phaseProductWeight p u*E u) at H
  rw [phaseProductWeight_total p (fun i => phaseBoxGeometricLaw_total (hq₀ i) K),
    one_mul] at H
  exact H.trans_eq (mul_comm _ _)

#print axioms phaseBoxGeometricLaw_product_eq
#print axioms schurPhaseBox_conditionalMoment_le

end Nuttall
