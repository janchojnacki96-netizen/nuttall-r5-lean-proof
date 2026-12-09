import Nuttall.LimitTwoGeronimusHankelProduct
import Nuttall.LimitTwoModeCofactorSigns
import Nuttall.LimitTwoCoefficientTransfer
import Nuttall.LimitTwoGeronimusScalar
import Nuttall.LimitTwoGeronimusSigns

/-! Signed Geronimus scalar of the first model. Full-theta comparison is
not assumed or claimed here. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix
open scoped BigOperators

private def cofactorTriangle (P : ℕ) : ℕ := P*(P-1)/2

private theorem cofactorTriangle_succ (P : ℕ) :
    cofactorTriangle (P+1) = P+cofactorTriangle P := by
  simp only [cofactorTriangle, ← Nat.choose_two_right]
  simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' P 1

private theorem cofactorTriangle_pair (P : ℕ) :
    (-1:ℝ)^(cofactorTriangle P + cofactorTriangle (P+1)) = (-1:ℝ)^P := by
  rw [cofactorTriangle_succ, show cofactorTriangle P+(P+cofactorTriangle P) =
    P + 2*cofactorTriangle P by omega, pow_add, pow_mul]
  norm_num

private theorem cofactorSignedRatio_pos {m n : ℕ} {a b : ℝ}
    (ha : 0 < (-1:ℝ)^m*a) (hb : 0 < (-1:ℝ)^n*b) :
    0 < (-1:ℝ)^(m+n)*(a/b) := by
  have E : (-1:ℝ)^(m+n)*(a/b) = ((-1:ℝ)^m*a)/((-1:ℝ)^n*b) := by
    rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev, ← inv_pow, inv_neg, inv_one]
    ring
  rw [E]
  exact div_pos ha hb

private theorem firstModeAugmentedMinor_zero_signed_pos {P n : ℕ} {t r B : ℝ} (ht : 0 ≤ t)
    (hidx : P-1 ≤ n+2) (h : ModeCofactorBudgetHyp P n r (Real.pi*Real.exp (4*t)) B) :
    0 < (-1:ℝ)^(cofactorTriangle P) * (firstModeAugmentedMinorMatrix n (0 : Fin (P+1)) t).det := by
  have hI := (modeCofactorIntegral_ratio_le_finiteBudget h (0 : Fin (P+1))).1
  have E := firstModeAugmentedMinor_det_eq_signed_integral hidx (0 : Fin (P+1)) ht
  change _ = modeCofactorShiftScale P t * modeCofactorIntegral _ n (0 : Fin (P+1)) at E
  have H := mul_pos (modeCofactorShiftScale_pos P t) hI
  rw [← E, ← mul_assoc] at H
  exact (mul_pos_iff_of_pos_left (by positivity)).mp H

private theorem firstModeMomentHankel_signed_pos {P n a : ℕ} {t r B : ℝ} (ht : 0 ≤ t)
    (hidx : P-1 ≤ n+2) (ha : n+2-(P-1) = a)
    (h : ModeCofactorBudgetHyp P n r (Real.pi*Real.exp (4*t)) B) :
    0 < (-1:ℝ)^(cofactorTriangle P) *
      (Matrix.of fun i j : Fin P => firstModeMoment t (i.val+j.val+a)).det := by
  have E : (Matrix.of fun i j : Fin P => firstModeMoment t (i.val+j.val+a)) =
      firstModeAugmentedMinorMatrix n (0 : Fin (P+1)) t := by
    ext i j
    simp only [firstModeMoment, firstModeAugmentedMinorMatrix, Matrix.of_apply,
      Fin.succAbove_zero, Fin.val_succ, ha]
    exact congrArg (fun k => psiFirstMode k t) (by omega)
  rw [E]
  exact firstModeAugmentedMinor_zero_signed_pos ht hidx h

private theorem firstModeColumn_zero_signed_pos {P : ℕ} (hP : 0 < P) {t r B : ℝ}
    (ht : 0 ≤ t)
    (hA : ModeCofactorBudgetHyp (P+1) (P+1-2) r (Real.pi*Real.exp (4*t)) B)
    (hC : ModeCofactorBudgetHyp P P r (Real.pi*Real.exp (4*t)) B) :
    0 < (-1:ℝ)^P * firstInverseColumn (firstModeMoment t) (P+1) 0 := by
  have hD := firstModeShiftedMoment_det_signed_pos (by omega) ht hA
  have hn := (mul_ne_zero_iff.mp hD.ne').2
  have hM := firstModeAugmentedMinor_zero_signed_pos ht (by omega) hC
  rw [firstModeFirstInverseColumn_eq_cofactor 0 t hn, firstModeShiftedMoment_minor_eq_augmented hP,
    Fin.val_zero, pow_zero, one_mul]
  have H := cofactorSignedRatio_pos hM hD
  change 0 < (-1:ℝ)^(cofactorTriangle P + cofactorTriangle (P+1)) * _ at H
  rwa [cofactorTriangle_pair] at H

/-- All signed determinant checks in the model scalar argument,
with the two physical rank parameters kept separate. -/
theorem firstModeScalar_mul_columnZero_neg {Q : ℕ} (hQ : 3 ≤ Q) {t r r' B B' : ℝ} (ht : 0 ≤ t)
    (hA : ModeCofactorBudgetHyp Q (Q-2) r (Real.pi*Real.exp (4*t)) B)
    (hC : ModeCofactorBudgetHyp (Q-1) (Q-1) r (Real.pi*Real.exp (4*t)) B)
    (hG₂ : ModeCofactorBudgetHyp Q (Q-1) r (Real.pi*Real.exp (4*t)) B)
    (hA' : ModeCofactorBudgetHyp (Q+1) ((Q+1)-2) r' (Real.pi*Real.exp (4*t)) B')
    (hC' : ModeCofactorBudgetHyp Q Q r' (Real.pi*Real.exp (4*t)) B')
    (hG₀ : ModeCofactorBudgetHyp (Q+1) (Q-2) r' (Real.pi*Real.exp (4*t)) B') :
    let h := firstModeMoment t
    let c := firstInverseColumn h Q
    let C := firstInverseColumn h (Q+1)
    let d := columnDifference c C
    C 0 * c ⟨0, by omega⟩ < 0 ∧
      (momentPair h 0 d / d 0) * c ⟨0, by omega⟩ < 0 := by
  intro h c C d
  let z : Fin Q := ⟨0, by omega⟩
  have hAs := firstModeShiftedMoment_det_signed_pos (by omega) ht hA
  have hAs' := firstModeShiftedMoment_det_signed_pos (by omega) ht hA'
  have hn := (mul_ne_zero_iff.mp hAs.ne').2
  have hn' := (mul_ne_zero_iff.mp hAs'.ne').2
  have hc : 0 < (-1:ℝ)^(Q-1) * c z := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show Q ≠ 0 by omega)
    exact firstModeColumn_zero_signed_pos (by omega) ht hA hC
  have hCpos : 0 < (-1:ℝ)^Q * C 0 := firstModeColumn_zero_signed_pos (by omega) ht hA' hC'
  have hs : (-1:ℝ)^Q * (-1:ℝ)^(Q-1) = -1 := by
    rw [← pow_add, show Q+(Q-1) = 2*(Q-1)+1 by omega, pow_add, pow_mul]
    norm_num
  have hop : C 0 * c z < 0 := by
    have H := mul_pos hCpos hc
    rwa [mul_mul_mul_comm, hs, neg_one_mul, neg_pos] at H
  have hd : d 0 ≠ 0 := (abs_columnDifference_zero_of_opposite_signs (by omega) c C hop).2
  have hG₀' := firstModeMomentHankel_signed_pos (a := 0) ht (by omega) (by omega) hG₀
  have hG₂' := firstModeMomentHankel_signed_pos (a := 2) ht (by omega) (by omega) hG₂
  have hGn := (mul_ne_zero_iff.mp hG₂'.ne').2
  have e := geronimus_scalar_eq_determinant_ratio h c C
    (firstInverseColumn_equations h Q hn) (firstInverseColumn_equations h (Q+1) hn') hd hGn
  have hγ := cofactorSignedRatio_pos hG₀' hG₂'
  rw [Nat.add_comm (cofactorTriangle (Q+1)), cofactorTriangle_pair] at hγ
  change 0 < (-1:ℝ)^Q *
    ((Matrix.of fun i j : Fin (Q+1) => h (i.val+j.val)).det /
      (Matrix.of fun i j : Fin Q => h (i.val+j.val+2)).det) at hγ
  rw [← e] at hγ
  refine ⟨hop, ?_⟩
  have H := mul_pos hγ hc
  change (_ : ℝ) < _
  rwa [mul_mul_mul_comm, hs, neg_one_mul, neg_pos] at H

private theorem cofactor_firstModel_env {Q : ℕ} (hQ : 1 < Q) (j : ℕ) :
    0 ≤ 42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j / (j.factorial:ℝ) := by
  have hc : 0 ≤ modeCofactorShapeConst := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hl := Real.log_pos (show (1:ℝ) < Q by exact_mod_cast hQ)
  positivity

/-- Uniform compact bound for the real first-model scalar, now obtained
from the actual model signs and not from a sign input. -/
theorem firstModeScalar_and_hankelProduct_le_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ hQ₀ : 0 < Q, ∀ t ∈ Icc (0:ℝ) T,
      let h := firstModeMoment t
      let c := firstInverseColumn h Q
      let C := firstInverseColumn h (Q+1)
      let d := columnDifference c C
      |momentPair h 0 d / d 0| * |c ⟨0,hQ₀⟩| ≤
        336*modeCofactorShapeConst*(Q:ℝ)^3/Real.log Q ∧
      |scalarHankelDet h (Q+1) 0 / scalarHankelDet h Q 2| *
        |scalarHankelDet h (Q-1) 3 / scalarHankelDet h Q 1| ≤
        336*modeCofactorShapeConst*(Q:ℝ)^3/Real.log Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (modeCofactorBudgetHyp_eventually_logCut (Real.pi*Real.exp (4*T)))
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (firstMode_matrix_unconditional_magnitude_eventually_compact T)
  filter_upwards [eventually_ge_atTop (3:ℕ), eventually_ge_atTop N, eventually_ge_atTop N'] with Q hQ hQn hQn'
  intro hQ₀ t ht h c C d
  let z : Fin Q := ⟨0,hQ₀⟩
  let X := Real.pi*Real.exp (4*t)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three]) (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hXT : X ≤ Real.pi*Real.exp (4*T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le
  let H := hN Q hQn
  let H' := hN (Q+1) (by omega)
  obtain ⟨hA, _⟩ := H Q (Q-2) (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hC, _⟩ := H (Q-1) (Q-1) (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hG₂, _⟩ := H Q (Q-1) (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hA', _⟩ := H' (Q+1) ((Q+1)-2) (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hC', _⟩ := H' Q Q (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hG₀, _⟩ := H' (Q+1) (Q-2) (by omega) (by omega) (by omega) (by omega) X hX hXT
  obtain ⟨hop, hγ⟩ := firstModeScalar_mul_columnZero_neg hQ ht.1 hA hC hG₂ hA' hC' hG₀
  change C 0 * c z < 0 at hop
  change (momentPair h 0 d / d 0) * c z < 0 at hγ
  have hd := abs_columnDifference_zero_of_opposite_signs hQ₀ c C hop
  have hAₙ := (mul_ne_zero_iff.mp (firstModeShiftedMoment_det_signed_pos (by omega) ht.1 hA).ne').2
  have hAₙ' := (mul_ne_zero_iff.mp (firstModeShiftedMoment_det_signed_pos (by omega) ht.1 hA').ne').2
  have hx := (firstModeBorderVector_zero_pos (by omega) ht.1 hA).le
  have he := geronimus_identity_of_nonsingular_blocks h hQ₀ hAₙ hAₙ' hd.2
  have he' : -borderVector h Q z = geronimusCorrection h c C z.succ :=
    congrFun he z.succ
  have hscalar := modelScalar_mul_columnZero_le hQ₀ h c C (borderVector h Q z) hx hγ.le he'
  let mag (k j : ℕ) := 42*(k:ℝ) * (modeCofactorShapeConst*(k:ℝ)^2/Real.log k)^j / (j.factorial:ℝ)
  let F (j : ℕ) := max (mag Q j) (mag (Q+1) j)
  have hF (j : ℕ) : 0 ≤ F j :=
    (cofactor_firstModel_env (show 1 < Q by omega) j).trans (le_max_left _ _)
  have hc₀ : c z ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at hop
    exact (lt_irrefl _ hop)
  have hC₀ : C 0 ≠ 0 := by
    intro hn
    rw [hn, zero_mul] at hop
    exact (lt_irrefl _ hop)
  have hsmall : ∀ j : Fin Q, |c j| ≤ |c z| * F j.val := by
    intro j
    have Hs := (hN' Q hQn' t ht).1
    have HH : |c j / c z| ≤ mag Q j.val := by
      cases Q with
      | zero => omega
      | succ p => exact Hs j
    rw [abs_div] at HH
    have HR : mag Q j.val ≤ F j.val := le_max_left _ _
    simpa only [mul_comm] using (div_le_iff₀ (abs_pos.mpr hc₀)).mp (HH.trans HR)
  have hlarge : ∀ j : Fin (Q+1), |C j| ≤ |C 0| * F j.val := by
    intro j
    have Hs := (hN' (Q+1) (by omega) t ht).1
    have HH : |C j / C 0| ≤ mag (Q+1) j.val := Hs j
    rw [abs_div] at HH
    have HR : mag (Q+1) j.val ≤ F j.val := le_max_right _ _
    simpa only [mul_comm] using (div_le_iff₀ (abs_pos.mpr hC₀)).mp (HH.trans HR)
  have hdiff := normalized_columnDifference_abs_le hQ₀ c C F hd.1 hd.2 hsmall hlarge hF z.succ
  have Hbound : |momentPair h 0 d / d 0| * |c z| ≤
      336*modeCofactorShapeConst*(Q:ℝ)^3/Real.log Q := by
    refine hscalar.trans (hdiff.trans ?_)
    change max (mag Q 1) (mag (Q+1) 1) ≤ _
    have hR : (2:ℝ) ≤ Q := by exact_mod_cast (show 2 ≤ Q by omega)
    have hL := Real.log_pos (show (1:ℝ) < Q by linarith)
    have hL' := Real.log_pos (show (1:ℝ) < ((Q+1:ℕ):ℝ) by push_cast; linarith)
    have hlog : Real.log Q ≤ Real.log ((Q+1:ℕ):ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hConst : 0 ≤ modeCofactorShapeConst := (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)
    have hpow : (((Q+1:ℕ):ℝ))^3 ≤ (2*(Q:ℝ))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    apply max_le
    · have H : mag Q 1 = 42*modeCofactorShapeConst*(Q:ℝ)^3/Real.log Q := by
        simp only [mag, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        ring
      rw [H]
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith [mul_nonneg hConst (pow_nonneg (show (0:ℝ) ≤ Q by positivity) 3)]
    · have H : mag (Q+1) 1 = 42*modeCofactorShapeConst*(((Q+1:ℕ):ℝ))^3/Real.log ((Q+1:ℕ):ℝ) := by
        simp only [mag, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        ring
      rw [H]
      refine (div_le_div_of_nonneg_left (by positivity) hL hlog).trans ?_
      apply div_le_div_of_nonneg_right _ hL.le
      have HH := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 42*modeCofactorShapeConst by positivity)
      nlinarith

  have Hsign := firstModeMomentHankel_signed_pos (a := 2) ht.1 (by omega) (by omega) hG₂
  have Hnz : scalarHankelDet h Q 2 ≠ 0 := (mul_ne_zero_iff.mp Hsign.ne').2
  have He := geronimus_scalar_abs_product_eq h hQ₀ hAₙ hAₙ' hd.2 Hnz
  exact ⟨Hbound, He ▸ Hbound⟩

theorem firstModeScalar_mul_columnZero_le_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ hQ₀ : 0 < Q, ∀ t ∈ Icc (0:ℝ) T,
      let h := firstModeMoment t
      let c := firstInverseColumn h Q
      let C := firstInverseColumn h (Q+1)
      let d := columnDifference c C
      |momentPair h 0 d / d 0| * |c ⟨0,hQ₀⟩| ≤
        336*modeCofactorShapeConst*(Q:ℝ)^3/Real.log Q :=
  (firstModeScalar_and_hankelProduct_le_eventually_compact T).mono
    (fun _ H hQ₀ t ht => (H hQ₀ t ht).1)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstModeScalar_mul_columnZero_neg

#print axioms Nuttall.LimitTwo.firstModeScalar_mul_columnZero_le_eventually_compact

#print axioms Nuttall.LimitTwo.firstModeScalar_and_hankelProduct_le_eventually_compact
