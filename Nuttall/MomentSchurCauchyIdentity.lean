import Nuttall.MomentSchurCauchyPairWeights
import Nuttall.MomentCauchyGeometricHasSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

namespace Nuttall

open scoped BigOperators

/-- On each fixed shape the finite sum over pairs is exactly the
product of the two Schur polynomials. -/
private theorem schurCauchy_pair_fiber_sum {R : Type*} [CommSemiring R] {n m L : ℕ}
    (μ : Fin L → ℕ) (x : Fin n → R) (y : Fin m → R)
    [Fintype {F : SchurCell μ → Fin n // SchurSemistandard μ F}]
    [Fintype {F : SchurCell μ → Fin m // SchurSemistandard μ F}] :
    (∑ P : {F : SchurCell μ → Fin n // SchurSemistandard μ F} ×
        {F : SchurCell μ → Fin m // SchurSemistandard μ F},
      (∏ c, x (P.1.val c))*(∏ c, y (P.2.val c))) =
      schurTableauPolynomial μ x * schurTableauPolynomial μ y := by
  classical
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  unfold schurTableauPolynomial
  rw [Finset.sum_subtype _ (mem_schurTableaux _),
      Finset.sum_subtype _ (mem_schurTableaux _)]

set_option maxHeartbeats 2000000 in
/-- Ordinary Cauchy identity for semistandard-tableau Schur
polynomials on two finite alphabets, with absolutely summable
matrix terms reindexed through the explicit growth bijection. -/
theorem schurCauchy_hasSum_rows {K : Type*} [NormedField K] [CompleteSpace K]
    {n m L : ℕ} (hn : n≤L+1) (x : Fin n → K) (y : Fin m → K)
    (hxy : ∀ i j, ‖x i*y j‖<1) :
    HasSum (fun μ : {μ : Fin (L+1) → ℕ // Antitone μ} =>
      schurTableauPolynomial μ.val x * schurTableauPolynomial μ.val y)
      (∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) := by
  classical
  let z : Fin n × Fin m → K := fun p => x p.1*y p.2
  have H := cauchy_matrix_hasSum z (fun p => hxy p.1 p.2)
  have HM : HasSum (fun w : Fin n → Fin m → ℕ =>
      ∏ p : Fin n × Fin m, (x p.1*y p.2) ^ w p.1 p.2)
      (∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) :=
    ((Equiv.curry (Fin n) (Fin m) ℕ).symm.hasSum_iff).mpr H
  let E := schurGrowthTableauEquiv_rows (m:=m) (L:=L+1) hn
  let T (P : SchurGrowthTableauPair n m (L+1)) :=
    (∏ c, x (P.2.1.val c))*(∏ c, y (P.2.2.val c))
  have HP : HasSum T (∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) := by
    apply E.hasSum_iff.mp
    have Hfun : T ∘ E = (fun w : Fin n → Fin m → ℕ =>
        ∏ p : Fin n × Fin m, (x p.1*y p.2) ^ w p.1 p.2) := by
      funext w
      exact schurCauchyPair_matrix_weight hn x y w
    rw [Hfun]
    exact HM
  refine HasSum.sigma
    (γ:=fun μ : {μ : Fin (L+1) → ℕ // Antitone μ} =>
      {F : SchurCell μ.val → Fin n // SchurSemistandard μ.val F} ×
        {F : SchurCell μ.val → Fin m // SchurSemistandard μ.val F})
    (f:=T) HP ?_
  intro μ
  letI : Fintype {F : SchurCell μ.val → Fin n // SchurSemistandard μ.val F} := Fintype.ofFinite _
  letI : Fintype {F : SchurCell μ.val → Fin m // SchurSemistandard μ.val F} := Fintype.ofFinite _
  rw [← schurCauchy_pair_fiber_sum μ.val x y]
  exact hasSum_fintype _

theorem schurCauchy_hasSum {K : Type*} [NormedField K] [CompleteSpace K]
    {n m L : ℕ} (hn : n≤L) (_hm : m≤L) (x : Fin n → K) (y : Fin m → K)
    (hxy : ∀ i j, ‖x i*y j‖<1) :
    HasSum (fun μ : {μ : Fin (L+1) → ℕ // Antitone μ} =>
      schurTableauPolynomial μ.val x * schurTableauPolynomial μ.val y)
      (∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) :=
  schurCauchy_hasSum_rows (hn.trans (Nat.le_succ L)) x y hxy

/-- Direct dimension alignment for the rectangular determinant: one
row per letter of the distinguished (prefix) alphabet suffices. -/
theorem schurCauchy_hasSum_exact_height {K : Type*} [NormedField K] [CompleteSpace K]
    {n m : ℕ} (hn : 0<n) (x : Fin n → K) (y : Fin m → K)
    (hxy : ∀ i j, ‖x i*y j‖<1) :
    HasSum (fun μ : {μ : Fin n → ℕ // Antitone μ} =>
      schurTableauPolynomial μ.val x * schurTableauPolynomial μ.val y)
      (∏ p : Fin n × Fin m, (1-x p.1*y p.2)⁻¹) := by
  cases n with
  | zero => omega
  | succ n => exact schurCauchy_hasSum_rows (L:=n) le_rfl x y hxy

#print axioms schurCauchy_hasSum_exact_height

end Nuttall
