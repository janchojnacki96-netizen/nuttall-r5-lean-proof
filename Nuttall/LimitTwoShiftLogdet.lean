import Nuttall.LimitTwoShiftEntryMass
import Nuttall.ShiftDeterminantMargin
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Dimension-free log-determinant through an affine path, using the
entrywise mass for the perturbation and the operator norm for inverses. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix Polynomial
open scoped Matrix.Norms.L2Operator BigOperators Polynomial

private theorem abs_entry_le_l2op {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    |A i j| ≤ ‖A‖ := by
  let x := EuclideanSpace.single j (1:ℝ)
  let y := (EuclideanSpace.equiv (Fin k) ℝ).symm (A *ᵥ x)
  have hx : ‖x‖ = 1 := by simp [x, EuclideanSpace.single]
  have hy : y i = A i j := by simp [y, x, EuclideanSpace.single, Matrix.mulVec_single_one]
  have H := A.l2_opNorm_mulVec x
  rw [hx, mul_one] at H
  have E := PiLp.norm_apply_le y i
  rw [hy, Real.norm_eq_abs] at E
  exact E.trans H

/-- Dimension-free trace pairing. No bound on the number of rows
appears when the perturbation is measured in entrywise mass. -/
theorem abs_trace_mul_le_shiftEntryMass {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ) :
    |(A*E).trace| ≤ ‖A‖ * shiftEntryMass E := by
  unfold Matrix.trace shiftEntryMass
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  calc
    _ ≤ ∑ i : Fin k, |∑ j : Fin k, A i j * E j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖A‖*|E j i| := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_entry_le_l2op A i j) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]

private theorem det_one_add_line_hasDerivAt_zero {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    HasDerivAt (fun x : ℝ => (1 + x • B).det) B.trace 0 := by
  let P := (1 + (X : ℝ[X]) • B.map Polynomial.C).det
  have H := P.hasDerivAt 0
  change HasDerivAt (fun x : ℝ => P.eval x) (P.derivative.eval 0) 0 at H
  have hD : P.derivative.eval 0 = B.trace := Matrix.derivative_det_one_add_X_smul B
  rw [hD] at H
  convert H using 1
  funext x
  unfold P
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.add_apply, Matrix.smul_apply, h] <;> exact mul_comm _ _

private theorem det_affine_hasDerivAt {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ)
    (s : ℝ) (hs : (A+s • E).det ≠ 0) :
    HasDerivAt (fun x : ℝ => (A+x • E).det)
      ((A+s • E).det * (((A+s • E)⁻¹)*E).trace) s := by
  let B := A+s • E
  let F := B⁻¹*E
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hs
  have hs₀ : (fun x : ℝ => x-s) s = 0 := sub_self _
  have H0 : HasDerivAt (fun x : ℝ => (1 + x • F).det) F.trace ((fun x : ℝ => x-s) s) := by
    rw [hs₀]
    exact det_one_add_line_hasDerivAt_zero F
  have H1 : HasDerivAt (fun x : ℝ => x-s) 1 s := (hasDerivAt_id s).sub_const s
  have h := HasDerivAt.comp (h := fun x : ℝ => x-s) s H0 H1
  have hh := h.const_mul B.det
  have H : (fun x : ℝ => (A+x • E).det) =
      fun x => B.det * (1+(x-s) • F).det := by
    funext x
    rw [← Matrix.det_mul, mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B hB, Matrix.one_mul]
    unfold B
    rw [add_assoc, ← add_smul, show s+(x-s)=x by ring]
  rw [H]
  simpa only [B, F, Function.comp_apply, mul_one] using hh

private theorem logdet_affine_hasDerivAt {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ)
    (s : ℝ) (hs : (A+s • E).det ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log (A+x • E).det) ((((A+s • E)⁻¹)*E).trace) s := by
  have H := (det_affine_hasDerivAt A E s hs).log hs
  simpa only [mul_div_cancel_left₀ _ hs] using H

/-- Affine log-determinant comparison under a uniform inverse bound.
Real.log here is the logarithm of the absolute determinant; nonvanishing
is the only condition required to differentiate it. -/
theorem shiftLogdet_affine_le_of_inverse_bound {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ) (K : ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, (A+s • E).det ≠ 0 ∧ ‖(A+s • E)⁻¹‖ ≤ K) :
    |Real.log (A+E).det-Real.log A.det| ≤ K*shiftEntryMass E := by
  let f (x : ℝ) := Real.log (A+x • E).det
  let f' (x : ℝ) := (((A+x • E)⁻¹)*E).trace
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := by
    intro x hx
    exact (logdet_affine_hasDerivAt A E x (h x hx).1).continuousAt.continuousWithinAt
  have hder (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (f' x) x :=
    logdet_affine_hasDerivAt A E x (h x (Ioo_subset_Icc_self hx)).1
  obtain ⟨x,hx,hxe⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0:ℝ) < 1) hf hder
  have H := (abs_trace_mul_le_shiftEntryMass ((A+x • E)⁻¹) E).trans
    (mul_le_mul_of_nonneg_right (h x (Ioo_subset_Icc_self hx)).2
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  change |f' x| ≤ _ at H
  rw [hxe] at H
  simpa only [f, sub_zero, div_one, zero_smul, add_zero, one_smul] using H

private theorem shiftSignMatrix_norm_le (k : ℕ) : ‖shiftSignMatrix k‖ ≤ 1 := by
  change ‖Matrix.diagonal (fun i : Fin k => (-1:ℝ)^i.val)‖ ≤ 1
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp)

private theorem shiftSignMatrix_square (k : ℕ) :
    shiftSignMatrix k * shiftSignMatrix k = 1 := by
  change Matrix.diagonal (fun i : Fin k => (-1:ℝ)^i.val) *
      Matrix.diagonal (fun i : Fin k => (-1:ℝ)^i.val) = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← mul_pow]
  norm_num

private theorem shift_inverse_bound_of_sign_margin {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {ρ : ℝ} (hρ : ρ < 1) (hA : ‖A-shiftSignMatrix k‖ ≤ ρ) :
    A.det ≠ 0 ∧ ‖A⁻¹‖ ≤ (1-ρ)⁻¹ := by
  let J := shiftSignMatrix k
  have hJ := shiftSignMatrix_norm_le k
  have hJJ := shiftSignMatrix_square k
  have h := signed_det_pos_of_norm_sub_shiftSignMatrix_lt A (hA.trans_lt hρ)
  have hn := (mul_ne_zero_iff.mp h.ne').2
  have hU := isUnit_iff_ne_zero.mpr hn
  have E : A⁻¹ = J + (A⁻¹*(J-A))*J := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ J J, hJJ, Matrix.mul_one,
      Matrix.nonsing_inv_mul A hU, Matrix.one_mul]
    abel
  have hnear : ‖J-A‖ ≤ ρ := by rw [← norm_neg, neg_sub]; exact hA
  have H : ‖A⁻¹‖ ≤ 1 + ‖A⁻¹‖*ρ := by
    calc
      _ = ‖J+(A⁻¹*(J-A))*J‖ := congrArg norm E
      _ ≤ ‖J‖ + ‖(A⁻¹*(J-A))*J‖ := norm_add_le _ _
      _ ≤ 1 + ‖A⁻¹‖*ρ := by
        apply add_le_add hJ
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) hJ).trans ?_
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hnear (norm_nonneg _))
  refine ⟨hn, ?_⟩
  have H' : ‖A⁻¹‖*(1-ρ) ≤ 1 := by
    rw [mul_sub, mul_one]
    linarith only [H]
  conv_rhs => rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
  exact H'

/-- The common operator margin used in §3 yields the desired uniform,
dimension-free log determinant comparison in entrywise mass. -/
theorem shiftLogdet_abs_le_of_sign_margin {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ)
    {ρ : ℝ} (hρ : ρ < 1)
    (h₀ : ‖A-shiftSignMatrix k‖ ≤ ρ) (h₁ : ‖A+E-shiftSignMatrix k‖ ≤ ρ) :
    |Real.log (A+E).det-Real.log A.det| ≤ (1-ρ)⁻¹*shiftEntryMass E := by
  apply shiftLogdet_affine_le_of_inverse_bound
  intro s hs
  apply shift_inverse_bound_of_sign_margin _ hρ
  have hE : A+s • E-shiftSignMatrix k =
      (1-s) • (A-shiftSignMatrix k) + s • (A+E-shiftSignMatrix k) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2), Real.norm_of_nonneg hs.1]
  calc
    _ ≤ (1-s)*ρ+s*ρ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left h₁ hs.1)
    _ = _ := by ring

/-- The order-k Wronskian of the consecutive first-mode weights,
with the same degree convention as the full shifted moments. -/
noncomputable def modelTailWeightWronskian (L k : ℕ) (u : ℝ) : ℝ :=
  (Matrix.of fun (i j : Fin k) => iteratedDeriv i.val (tailMomentWeight (L+j.val-1)) u).det

private theorem signed_modelTailWeightWronskian_eq_hankel {L k : ℕ}
    (hL : k ≤ L) (u : ℝ) :
    (-1:ℝ)^(k*(k-1)/2)*modelTailWeightWronskian L k u =
      (Matrix.of fun (i j : Fin k) => tailMomentWeight (L+k-2-(i.val+j.val)) u).det := by
  let A := Matrix.of fun (i j : Fin k) => iteratedDeriv i.val (tailMomentWeight (L+j.val-1)) u
  have E : A.submatrix id Fin.revPerm =
      Matrix.of (fun (i j : Fin k) => tailMomentWeight (L+k-2-(i.val+j.val)) u) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [A, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    rw [iteratedDeriv_tailMomentWeight (by omega)]
    exact congrArg (fun m => tailMomentWeight m u) (by omega)
  have he : (((Equiv.Perm.sign (@Fin.revPerm k) : ℤˣ) : ℤ) : ℝ) =
      (-1:ℝ)^(k*(k-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]
  change (-1:ℝ)^(k*(k-1)/2)*A.det = _
  rw [← E, Matrix.det_permute', he]

/-- The first-mode prefix has the exact same signed congruence
factor as the full prefix. This version does not require avoiding
theta knots, since the model is polynomial. -/
theorem modelTailWeightWronskian_eq_signed_shiftDet {L k : ℕ} (hL : k ≤ L)
    {u : ℝ} (hu : 0 < u) :
    let M := L+k-2
    let S := shiftHankelBasis M k u
    let U := (u^M/(M.factorial:ℝ))^k
    let ε := (-1:ℝ)^(k*(k-1)/2)
    modelTailWeightWronskian L k u = (U/(S.det^2)*ε)*(correctedShiftCore M k u 0).det := by
  intro M S U ε
  let H := Matrix.of fun (i j : Fin k) => tailMomentWeight (M-(i.val+j.val)) u
  let A := correctedShiftCore M k u 0
  have hk : 2*(k-1) ≤ M := by unfold M; omega
  have hS : 0 < S.det := det_shiftHankelBasis_pos (by omega) hu
  have hε : ε ≠ 0 := by unfold ε; positivity
  have hε₂ : ε*ε = 1 := by unfold ε; rw [← mul_pow]; norm_num
  have hG := congrArg Matrix.det (shiftHankel_single_congruence hk u 0)
  rw [show u*(1-0) = u by ring] at hG
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hG
  change S.det*H.det*S.det = U*A.det at hG
  have E := signed_modelTailWeightWronskian_eq_hankel hL u
  change ε*modelTailWeightWronskian L k u = H.det at E
  apply (mul_left_cancel₀ hε)
  rw [E, show ε*((U/(S.det^2)*ε)*A.det) = U*A.det / S.det^2 by
    calc
      _ = (ε*ε)*(U*A.det / S.det^2) := by ring
      _ = _ := by rw [hε₂, one_mul]]
  apply (eq_div_iff (pow_ne_zero _ hS.ne')).mpr
  linear_combination hG

/-- Positivity of every model prefix follows from the same signed
operator margin, including at the knots of the full theta family. -/
theorem modelTailWeightWronskian_pos_of_norm_margin {L k : ℕ} (hL : k ≤ L)
    {u : ℝ} (hu : 0 < u)
    (h : ‖correctedShiftCore (L+k-2) k u 0-shiftSignMatrix k‖ < 1) :
    0 < modelTailWeightWronskian L k u := by
  have hs := signed_det_pos_of_norm_sub_shiftSignMatrix_lt _ h
  have hb : 0 < (shiftHankelBasis (L+k-2) k u).det := det_shiftHankelBasis_pos (by omega) hu
  rw [modelTailWeightWronskian_eq_signed_shiftDet hL hu, mul_assoc]
  exact mul_pos (by positivity) hs

/-- At every regular node, the common congruence normalizer cancels
literally in the logarithmic comparison of the actual prefix Wronskians.
The entry mass of the real shift sum is the only quantitative input. -/
theorem shiftedWeightWronskian_log_abs_le_of_margin {L k : ℕ} (hL : k ≤ L)
    {u : ℝ} (hu : 0 < u) (huK : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    {ρ : ℝ} (hρ : ρ < 1)
    (h₀ : ‖correctedShiftCore (L+k-2) k u 0 - shiftSignMatrix k‖ ≤ ρ)
    (h₁ : ‖summedCorrectedShiftCore (L+k-2) k u - shiftSignMatrix k‖ ≤ ρ) :
    |Real.log (shiftedMomentWronskian L k u)-Real.log (modelTailWeightWronskian L k u)| ≤
      (1-ρ)⁻¹ * shiftEntryMass
        (summedCorrectedShiftCore (L+k-2) k u - correctedShiftCore (L+k-2) k u 0) := by
  let M := L+k-2
  let H := shiftedMomentHankel M k u
  let A := summedCorrectedShiftCore M k u
  let A₀ := correctedShiftCore M k u 0
  let ε := (-1:ℝ)^(k*(k-1)/2)
  let S := shiftHankelBasis M k u
  let U := (u^M/(M.factorial:ℝ))^k
  let c := U/(S.det^2)*ε
  have hk : 2*(k-1) ≤ M := by unfold M; omega
  have hS : 0 < S.det := det_shiftHankelBasis_pos (by omega) hu
  have hU : 0 < U := by unfold U; positivity
  have hε : ε ≠ 0 := by unfold ε; positivity
  have hc : c ≠ 0 := by unfold c; positivity
  have hε₂ : ε*ε = 1 := by unfold ε; rw [← mul_pow]; norm_num
  have hF := congrArg Matrix.det (shiftHankel_congruence hk hu)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hF
  change S.det*H.det*S.det = U*A.det at hF
  have hW : shiftedMomentWronskian L k u = c*A.det := by
    have E := signed_shiftedMomentWronskian_eq_hankel hL huK
    change ε*shiftedMomentWronskian L k u = H.det at E
    apply (mul_left_cancel₀ hε)
    rw [E, show ε*(c*A.det) = U*A.det / S.det^2 by
      unfold c
      calc
        _ = (ε*ε)*(U*A.det / S.det^2) := by ring
        _ = _ := by rw [hε₂, one_mul]]
    apply (eq_div_iff (pow_ne_zero _ hS.ne')).mpr
    linear_combination hF
  have hW₀ : modelTailWeightWronskian L k u = c*A₀.det :=
    modelTailWeightWronskian_eq_signed_shiftDet hL hu
  have hA := (shift_inverse_bound_of_sign_margin A hρ h₁).1
  have hA₀ := (shift_inverse_bound_of_sign_margin A₀ hρ h₀).1
  rw [hW, hW₀, Real.log_mul hc hA, Real.log_mul hc hA₀, add_sub_add_left_eq_sub]
  have hsum : A₀+(A-A₀) = A := by abel
  change _ ≤ (1-ρ)⁻¹ * shiftEntryMass (A-A₀)
  exact (by
    have H := shiftLogdet_abs_le_of_sign_margin A₀ (A-A₀) hρ h₀ (hsum.symm ▸ h₁)
    simpa only [hsum] using H)

/-- The diagonal sign matrix has exactly the column-reversal sign. -/
theorem det_shiftSignMatrix_exact (k : ℕ) :
    (shiftSignMatrix k).det = (-1:ℝ)^(k*(k-1)/2) := by
  change (diagonal (fun i : Fin k => (-1:ℝ)^i.val)).det = _
  rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i),
    Finset.sum_range_id]

/-- At every regular point in the operator ball, the signed determinant
relative to J is positive, independently of the parity of that rank. -/
theorem shiftDet_ratio_sign_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ‖A-shiftSignMatrix k‖ < 1) :
    0 < A.det/(shiftSignMatrix k).det := by
  rw [det_shiftSignMatrix_exact, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one, mul_comm]
  exact signed_det_pos_of_norm_sub_shiftSignMatrix_lt A hA

/-- Explicit absolute-determinant form of the comparison. The proof of
the log comparison uses the nonvanishing throughout the entire path. -/
theorem shiftLog_absDet_le_of_sign_margin {k : ℕ} (A E : Matrix (Fin k) (Fin k) ℝ)
    {ρ : ℝ} (hρ : ρ < 1)
    (h₀ : ‖A-shiftSignMatrix k‖ ≤ ρ) (h₁ : ‖A+E-shiftSignMatrix k‖ ≤ ρ) :
    |Real.log (|(A+E).det|) - Real.log (|A.det|)| ≤ (1-ρ)⁻¹*shiftEntryMass E := by
  simpa only [Real.log_abs] using shiftLogdet_abs_le_of_sign_margin A E hρ h₀ h₁

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.abs_trace_mul_le_shiftEntryMass
#print axioms Nuttall.LimitTwo.shiftLogdet_abs_le_of_sign_margin

#print axioms Nuttall.LimitTwo.shiftedWeightWronskian_log_abs_le_of_margin

#print axioms Nuttall.LimitTwo.shiftDet_ratio_sign_pos
#print axioms Nuttall.LimitTwo.shiftLog_absDet_le_of_sign_margin

#print axioms Nuttall.LimitTwo.modelTailWeightWronskian_pos_of_norm_margin
