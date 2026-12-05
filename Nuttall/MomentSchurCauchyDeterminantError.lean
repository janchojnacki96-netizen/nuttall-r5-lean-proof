import Nuttall.MomentSchurCauchyInfiniteTail
import Nuttall.MomentSchurLatticePolynomialBridge
import Nuttall.MomentCauchyFiniteRelativeError

namespace Nuttall

open scoped BigOperators
open Polynomial

abbrev SchurCauchyShape (n : ℕ) := {μ : Fin n → ℕ // Antitone μ}

def schurCauchyRectangleEmbedding (n r : ℕ) :
    SchurRectanglePartition n r ↪ SchurCauchyShape n where
  toFun μ := ⟨schurPartitionShape μ,schurPartitionShape_antitone μ⟩
  inj' := by
    intro μ ν H
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun (congrArg Subtype.val H) i)

noncomputable def schurCauchyRectangle (n r : ℕ) : Finset (SchurCauchyShape n) :=
  Finset.univ.map (schurCauchyRectangleEmbedding n r)

theorem mem_schurCauchyRectangle {n r : ℕ} (μ : SchurCauchyShape n) :
    μ ∈ schurCauchyRectangle n r ↔ ∀ i, μ.val i≤r := by
  constructor
  · intro H i
    obtain ⟨ν,_,rfl⟩ := Finset.mem_map.mp H
    exact schurPartitionShape_width ν i
  · intro H
    let ν : SchurRectanglePartition n r :=
      ⟨fun i => ⟨μ.val i,Nat.lt_succ_of_le (H i)⟩,fun i j h => μ.property h⟩
    exact Finset.mem_map.mpr ⟨ν,Finset.mem_univ _,rfl⟩

/-- Relative error formula for the actual finite Toeplitz section,
with all variables allowed to be repeated. The analytic input is
the uniform ratio bound and the sum of all ratio moduli. -/
theorem schurToeplitz_cauchy_relative_error {n r b : ℕ}
    (hn : 0<n) (x : Fin n → ℂ) (y : Fin b → ℂ) (hx : ∀ i, x i≠0)
    {q M : ℝ} (hq₀ : 0≤q) (hq₁ : q<1)
    (hq : ∀ i j, ‖(x i)⁻¹*y j‖≤q)
    (hM : (∑ p : Fin n × Fin b, ‖(x p.1)⁻¹*y p.2‖)≤M) :
    let a : ℤ → ℂ := fun k =>
      if k<0 then 0 else
        (∏ i, (1+C (Fin.addCases x y i)*X : ℂ[X])).coeff k.toNat
    let D := (Matrix.of (fun i j : Fin r => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det
    let A := ((∏ i, x i)^r)⁻¹*D
    let P := (∏ p : Fin n × Fin b, (1-(x p.1)⁻¹*y p.2))⁻¹
    ‖A-P‖ ≤ ‖P‖*Real.exp (-((r+1:ℕ):ℝ)*(1-q)/3+4*M/(1-q)) := by
  classical
  let z (p : Fin n × Fin b) : ℂ := (x p.1)⁻¹*y p.2
  let v : ℝ := 1+(1-q)/2
  let a : ℤ → ℂ := fun k =>
    if k<0 then 0 else (∏ i, (1+C (Fin.addCases x y i)*X : ℂ[X])).coeff k.toNat
  let D := (Matrix.of (fun i j : Fin r => a ((n:ℤ)+(j.val:ℤ)-(i.val:ℤ)))).det
  let A := ((∏ i, x i)^r)⁻¹*D
  let P := (∏ p : Fin n × Fin b, (1-z p))⁻¹
  let f (μ : SchurCauchyShape n) := schurTableauPolynomial μ.val (fun i => (x i)⁻¹) *
    schurTableauPolynomial μ.val y
  have E : A = ∑ μ ∈ schurCauchyRectangle n r, f μ := by
    have H := schurToeplitz_product_cauchyExpansion (r:=r) x y hx
    change D=(∏ i, x i)^r * ∑ ν : SchurRectanglePartition n r,
      schurTableauPolynomial (schurPartitionShape ν) (fun i => (x i)⁻¹) *
        schurTableauPolynomial (schurPartitionShape ν) y at H
    have W : (∏ i, x i)^r≠0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
    unfold A schurCauchyRectangle
    rw [H,← mul_assoc,inv_mul_cancel₀ W,one_mul,Finset.sum_map] <;> rfl
  change ‖A-P‖ ≤ ‖P‖*Real.exp _
  apply cauchy_finite_relative_error_le Finset.univ z hq₀ hq₁
    (fun p _ => hq p.1 p.2) hM (r+1) A
  change ‖A-P‖ ≤ (v^(r+1))⁻¹ * (∏ p : Fin n × Fin b, (1-v*‖z p‖)⁻¹)
  have hv : 1≤v := by dsimp [v]; linarith
  have hxy (i : Fin n) (j : Fin b) : ‖(x i)⁻¹*y j‖<1 :=
    (hq i j).trans_lt hq₁
  have hratio (i : Fin n) (j : Fin b) :
      ‖(x i)⁻¹‖*(v*‖y j‖)=v*‖z (i,j)‖ := by
    dsimp only [z]
    rw [norm_mul]
    ring
  have hvq : v*q<1 := by
    dsimp [v]
    nlinarith only [hq₁,sq_pos_of_ne_zero (show 1-q≠0 by linarith)]
  have habs (i : Fin n) (j : Fin b) : ‖(x i)⁻¹‖*(v*‖y j‖)<1 := by
    rw [hratio]
    exact (mul_le_mul_of_nonneg_left (hq i j) (zero_le_one.trans hv)).trans_lt hvq
  have H := (show ‖(∏ p : Fin n × Fin b, (1-z p)⁻¹) -
        ∑ μ ∈ schurCauchyRectangle n r, f μ‖ ≤
      (v^(r+1))⁻¹ * (∏ p : Fin n × Fin b, (1-‖(x p.1)⁻¹‖*(v*‖y p.2‖))⁻¹) from by
    cases n with
    | zero => omega
    | succ n =>
      exact schurCauchy_omitted_rectangle_norm_le_rows (L:=n) le_rfl _ _ hv
        hxy habs _ mem_schurCauchyRectangle)
  dsimp only [P]
  rw [← Finset.prod_inv_distrib,E,norm_sub_rev]
  simpa only [hratio] using H

#print axioms schurToeplitz_cauchy_relative_error

end Nuttall
