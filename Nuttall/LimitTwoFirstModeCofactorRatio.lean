import Nuttall.LimitTwoModeCofactorPolynomial
import Nuttall.LimitTwoFirstModeWronskian
import Nuttall.LimitTwoGammaPositivePart

/-!
Physical first-model cofactors. Restore both the row powers and column
factorials, and make the adjacent-cofactor relation explicit.
-/

namespace Nuttall.LimitTwo

open Matrix Polynomial
open scoped BigOperators

/-- Elementary symmetric sum of degree k in the inverse fixed nodes. -/
noncomputable def modeInverseElementary {p : ℕ} (u : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin p)).powersetCard k, ∏ i ∈ s, (u i)⁻¹

private theorem coeff_modeNodeProduct {p : ℕ} (u : Fin p → ℝ) (k : ℕ) :
    (∏ i : Fin p, (1 - C ((u i)⁻¹) * X)).coeff k =
      (-1 : ℝ)^k * modeInverseElementary u k := by
  classical
  have E (i : Fin p) : 1 - C ((u i)⁻¹) * X = ((-1 : ℝ[X]) * C ((u i)⁻¹) * X) + 1 := by ring
  simp_rw [E]
  rw [Fintype.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  have F (s : Finset (Fin p)) :
      (∏ i ∈ s, (-1 : ℝ[X]) * C ((u i)⁻¹) * X) =
        monomial s.card ((-1 : ℝ)^s.card * ∏ i ∈ s, (u i)⁻¹) := by
    have hneg : (-1 : ℝ[X]) ^ s.card = C ((-1 : ℝ)^s.card) := by simp
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod, hneg, ← map_mul, C_mul_X_pow_eq_monomial]
  simp_rw [F, Polynomial.finsetSum_coeff, coeff_monomial]
  rw [← Finset.sum_filter, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter]
  unfold modeInverseElementary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2]

theorem coeff_normalizedModeNodePolynomial_succ {p : ℕ} (u : Fin p → ℝ) (α : ℝ) (j : ℕ) :
    (normalizedModeNodePolynomial u α).coeff (j+1) =
      (-1 : ℝ)^(j+1) * (modeInverseElementary u (j+1) + α * modeInverseElementary u j) := by
  let P := ∏ i : Fin p, (1 - C ((u i)⁻¹) * X)
  have he : normalizedModeNodePolynomial u α = P - (C α * P) * X := by
    unfold normalizedModeNodePolynomial P
    ring
  rw [he, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
  dsimp only [P]
  rw [coeff_modeNodeProduct, coeff_modeNodeProduct, pow_succ]
  ring

/-- Determinant of p rows with the j-th physical first-mode weight omitted. -/
noncomputable def physicalOmittedModeMinor {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (j : Fin (p+1)) : ℝ :=
  (Matrix.of fun (i k : Fin p) => modeCorrected n (j.succAbove k) (u i)).det

private noncomputable def physicalOmittedCommonScale {p : ℕ} (u : Fin p → ℝ) (n : ℕ) : ℝ :=
  (∏ i : Fin p, (u i)^n) * ∏ l : Fin (p+1), (((n+l.val).factorial : ℝ)⁻¹)

theorem physicalOmittedModeMinor_eq_scale {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (j : Fin (p+1)) :
    physicalOmittedModeMinor u n j =
      physicalOmittedCommonScale u n * ((n+j.val).factorial : ℝ) * omittedModeMinor u n j := by
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i k =>
    u i ^ (j.succAbove k).val * (1 - u i / (n+(j.succAbove k).val+1 : ℝ))
  let d : Fin (p+1) → ℝ := fun l => ((n+l.val).factorial : ℝ)⁻¹
  have he : (Matrix.of fun (i k : Fin p) => modeCorrected n (j.succAbove k) (u i)) =
      Matrix.diagonal (fun i : Fin p => (u i)^n) * A * Matrix.diagonal (fun k : Fin p => d (j.succAbove k)) := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      A, d, modeCorrected, modeMonomial, pow_add, div_eq_mul_inv]
    ring
  have hd : (∏ k : Fin p, d (j.succAbove k)) = ((n+j.val).factorial : ℝ) *
      ∏ l : Fin (p+1), d l := by
    rw [Fin.prod_univ_succAbove d j]
    unfold d
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold physicalOmittedModeMinor
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hd]
  unfold physicalOmittedCommonScale
  change _ = _ * A.det
  ring

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
  rw [← pow_add, show n+n=2*n by omega, pow_mul]
  norm_num

/-- Adjacent cofactors in the actual model, before division by the base
cofactor. In particular no nonvanishing hypothesis on that minor is used.
The index j+1 ranges over every nonconstant column, from 1 to p. -/
theorem physicalOmittedModeMinor_adjacent_sum {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (hu : ∀ i, u i ≠ 0)
    (hA : polyGammaIntegral 0 (nodePolynomial u) (n+1) ≠ 0) (j : Fin p) :
    let α := polyGammaIntegral 0 (nodePolynomial u) n / polyGammaIntegral 0 (nodePolynomial u) (n+1)
    physicalOmittedModeMinor u n j.succ + physicalOmittedModeMinor u n j.castSucc =
      physicalOmittedModeMinor u n 0 * ((n+j.val+1).factorial : ℝ) / (n.factorial : ℝ) *
        (modeInverseElementary u (j.val+1) + α * modeInverseElementary u j.val) := by
  intro α
  let B := modeInverseElementary u (j.val+1) + α * modeInverseElementary u j.val
  have hp := congrArg (fun P : ℝ[X] => P.coeff (j.val+1))
    (omittedModePolynomial_eq_normalized u n hu hA)
  change (omittedModePolynomial u n).coeff (j.val+1) =
    (C ((-1:ℝ)^p * omittedModeMinor u n 0) * normalizedModeNodePolynomial u α).coeff (j.val+1) at hp
  rw [omittedModePolynomial_coeff_succ u n j, Polynomial.coeff_C_mul,
    coeff_normalizedModeNodePolynomial_succ u α j.val] at hp
  have hp' : omittedModeMinor u n j.succ + omittedModeMinor u n j.castSucc / (n+j.val+1:ℝ) =
      omittedModeMinor u n 0 * B := by
    apply (mul_left_cancel₀ (pow_ne_zero (p+j.val+1) (by norm_num : (-1:ℝ) ≠ 0)))
    simpa only [B, show p+j.val+1 = p+(j.val+1) by omega, pow_add] using
      hp.trans (by ring)
  have hfac : ((n+j.val+1).factorial : ℝ) / (n+j.val+1 : ℝ) = ((n+j.val).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  simp only [physicalOmittedModeMinor_eq_scale, Fin.val_succ, Fin.val_castSucc]
  change physicalOmittedCommonScale u n * ((n+(j.val+1)).factorial:ℝ) * omittedModeMinor u n j.succ +
      physicalOmittedCommonScale u n * ((n+j.val).factorial:ℝ) * omittedModeMinor u n j.castSucc =
    physicalOmittedCommonScale u n * ((n+0).factorial:ℝ) * omittedModeMinor u n 0 *
      ((n+j.val+1).factorial:ℝ) / (n.factorial:ℝ) * B
  rw [show n+(j.val+1) = n+j.val+1 by omega, add_zero, ← hfac]
  calc
    _ = physicalOmittedCommonScale u n * ((n+j.val+1).factorial:ℝ) *
        (omittedModeMinor u n j.succ + omittedModeMinor u n j.castSucc / (n+j.val+1:ℝ)) := by ring
    _ = _ := by rw [hp']; field_simp

/-- Exact recurrence for normalized physical cofactors, with correct sign
for the preceding coefficient and with the base ratio equal to one. -/
theorem physicalOmittedModeMinor_ratio_recurrence {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (hu : ∀ i, u i ≠ 0)
    (hA : polyGammaIntegral 0 (nodePolynomial u) (n+1) ≠ 0)
    (hM : physicalOmittedModeMinor u n 0 ≠ 0) :
    let α := polyGammaIntegral 0 (nodePolynomial u) n / polyGammaIntegral 0 (nodePolynomial u) (n+1)
    let R := fun j : Fin (p+1) => physicalOmittedModeMinor u n j / physicalOmittedModeMinor u n 0
    R 0 = 1 ∧ ∀ j : Fin p,
      R j.succ + R j.castSucc =
        ((n+j.val+1).factorial : ℝ) / (n.factorial : ℝ) *
          (modeInverseElementary u (j.val+1) + α * modeInverseElementary u j.val) := by
  intro α R
  refine ⟨div_self hM, ?_⟩
  intro j
  dsimp only [R]
  rw [← add_div, physicalOmittedModeMinor_adjacent_sum u n hu hA j]
  dsimp only [α]
  field_simp [hM, hA]
  <;> ring

/-- The elementary sums used in the absolute majorant are nonnegative on
nonnegative nodes; the zeroth sum is exactly one. -/
theorem modeInverseElementary_nonneg {p : ℕ} (u : Fin p → ℝ)
    (hu : ∀ i, 0 ≤ u i) (j : ℕ) : 0 ≤ modeInverseElementary u j := by
  exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hu i)

theorem physicalOmittedModeMinor_zero_pos {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (hord : StrictMono u) (hu : ∀ i, 0 < u i)
    (hA : 0 < polyGammaIntegral 0 (nodePolynomial u) (n+1)) :
    0 < physicalOmittedModeMinor u n 0 := by
  have hV : 0 < (vandermonde u).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ =>
      Finset.prod_pos fun j hj => sub_pos.mpr (hord (Finset.mem_Ioi.mp hj))
  have hProd : 0 < ∏ i : Fin p, u i := Finset.prod_pos fun i _ => hu i
  have hScale : 0 < physicalOmittedCommonScale u n := by
    unfold physicalOmittedCommonScale
    exact mul_pos (Finset.prod_pos fun i _ => pow_pos (hu i) _)
      (Finset.prod_pos fun i _ => inv_pos.mpr (by positivity))
  rw [physicalOmittedModeMinor_eq_scale, omittedModeMinor_zero_eq_gamma]
  positivity

/-- On the ordered positive cutoff cube, no minor nonvanishing or gamma
ratio assumption is needed. The exact recurrence gives a sum of the
already available inverse-node elementary moments as a pointwise upper
bound. It does not claim the same estimate outside the cube. -/
theorem physicalOmittedModeMinor_ratio_abs_le_on_cube {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hord : StrictMono u) (hu : ∀ i, 0 < u i) (huB : ∀ i, u i ≤ B)
    (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4 * Real.exp (-2)) :
    0 < physicalOmittedModeMinor u n 0 ∧
      ∀ j : Fin (p+1),
        |physicalOmittedModeMinor u n j / physicalOmittedModeMinor u n 0| ≤
          1 + ∑ l ∈ Finset.range j.val,
            ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
              (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l) := by
  obtain ⟨hA, hH, hα⟩ := fullGammaInverseMoment_ratio u hB (fun i => (hu i).le) huB n hcut
  have hbase := physicalOmittedModeMinor_zero_pos u n hord hu hA
  refine ⟨hbase, ?_⟩
  let α := polyGammaIntegral 0 (nodePolynomial u) n / polyGammaIntegral 0 (nodePolynomial u) (n+1)
  have hα₀ : 0 ≤ α := (div_pos hH hA).le
  let r (j : Fin (p+1)) := physicalOmittedModeMinor u n j / physicalOmittedModeMinor u n 0
  have hrec : r 0 = 1 ∧ ∀ j : Fin p,
      r j.succ + r j.castSucc =
        ((n+j.val+1).factorial : ℝ) / (n.factorial : ℝ) *
          (modeInverseElementary u (j.val+1) + α * modeInverseElementary u j.val) :=
    physicalOmittedModeMinor_ratio_recurrence u n (fun i => (hu i).ne') hA.ne' hbase.ne'
  let d (l : ℕ) := ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
    (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l)
  have he (l : ℕ) := modeInverseElementary_nonneg u (fun i => (hu i).le) l
  have hmajor (j : Fin (p+1)) : |r j| ≤ 1 + ∑ l ∈ Finset.range j.val, d l := by
    induction j using Fin.induction with
    | zero => simp [hrec.1]
    | succ i ih =>
      let N := ((n+i.val+1).factorial : ℝ) / (n.factorial : ℝ) *
        (modeInverseElementary u (i.val+1) + α * modeInverseElementary u i.val)
      have hN : 0 ≤ N := mul_nonneg (by positivity) (add_nonneg (he _) (mul_nonneg hα₀ (he _)))
      have hNd : N ≤ d i.val := by
        unfold N d
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (he i.val))
      have hEq : r i.succ = N - r i.castSucc := eq_sub_iff_add_eq.mpr (hrec.2 i)
      rw [hEq, Fin.val_succ, Finset.sum_range_succ, ← add_assoc]
      calc
        _ ≤ |N| + |r i.castSucc| := abs_sub _ _
        _ ≤ d i.val + (1 + ∑ l ∈ Finset.range i.val, d l) := by
          rw [abs_of_nonneg hN]
          exact add_le_add hNd ih
        _ = _ := add_comm _ _
  exact hmajor


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.physicalOmittedModeMinor_ratio_recurrence
#print axioms Nuttall.LimitTwo.physicalOmittedModeMinor_ratio_abs_le_on_cube
