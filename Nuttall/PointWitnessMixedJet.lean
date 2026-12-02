import Nuttall.PsiHankelJets
import Nuttall.SignedTailDeterminant
import Nuttall.WronskianObstruction

namespace Nuttall

open scoped BigOperators


/-- Entries beyond the number of integrations are derivatives of Phi.
This is the case needed for the higher anti-diagonals of both witnesses. -/
theorem iteratedDeriv_psi_at_add (m k : ℕ) (t : ℝ) :
    iteratedDeriv (m+k) (psi m) t = (-1:ℝ)^m * iteratedDeriv k W5.Phi t := by
  induction m with
  | zero => simp [psi]
  | succ m ih =>
    rw [show m.succ+k = (m+k)+1 by omega, iteratedDeriv_succ_psi_succ, ih, pow_succ]
    ring

/-- Matrix coefficient after removing the paired derivative signs. In
particular, the junction k=m is assigned Phi, not a tail moment. -/
noncomputable def pointWitnessJet (m k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ m then psi (m-k) t
  else (-1:ℝ)^(k-m) * iteratedDeriv (k-m) W5.Phi t

theorem iteratedDeriv_psi_eq_pointWitnessJet (m k : ℕ) (t : ℝ) :
    iteratedDeriv k (psi m) t = (-1:ℝ)^k * pointWitnessJet m k t := by
  by_cases hk : k ≤ m
  · simpa only [pointWitnessJet, if_pos hk] using iteratedDeriv_psi hk t
  · rw [pointWitnessJet, if_neg hk]
    have h : m+(k-m) = k := by omega
    rw [← h, iteratedDeriv_psi_at_add]
    have hsub : m+(k-m)-m = k-m := by omega
    rw [hsub,pow_add]
    have H : (-1:ℝ)^(k-m)*(-1:ℝ)^(k-m) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = (-1:ℝ)^m*((-1:ℝ)^(k-m)*(-1:ℝ)^(k-m))*iteratedDeriv (k-m) W5.Phi t := by
        rw [H,mul_one]
      _ = _ := by ring

noncomputable def pointWitnessHankel (m p : ℕ) (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => pointWitnessJet m (i.val+j.val) t

theorem wronskian_psi_eq_pointWitnessHankel_det (m p : ℕ) (t : ℝ) :
    wronskian (psi m) p t = (pointWitnessHankel m p t).det := by
  unfold wronskian
  rw [← det_remove_entry_signs (pointWitnessHankel m p t)]
  congr 1
  ext i j
  simpa only [Matrix.of_apply, pointWitnessHankel] using
    iteratedDeriv_psi_eq_pointWitnessJet m (i.val+j.val) t

/-- The witness archive scales anti-diagonal s by L^s, including its
negative indices. Positive row and column factors preserve every sign. -/
noncomputable def pointWitnessScaledHankel (L : ℝ) (m p : ℕ) (t : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => L^((m:ℤ)-1-(i.val:ℤ)-(j.val:ℤ))*pointWitnessHankel m p t i j

theorem pointWitnessScaledHankel_det_sign {L : ℝ} (hL : 0 < L)
    (m p : ℕ) (t : ℝ) (sign : ℝ) :
    (sign * (pointWitnessScaledHankel L m p t).det < 0 ↔
      sign * (pointWitnessHankel m p t).det < 0) := by
  let v : Fin p → ℝ := fun i => L^((m:ℤ)-1-(i.val:ℤ))
  let w : Fin p → ℝ := fun i => L^(-(i.val:ℤ))
  have hM : pointWitnessScaledHankel L m p t =
      Matrix.diagonal v * pointWitnessHankel m p t * Matrix.diagonal w := by
    ext i j
    simp only [pointWitnessScaledHankel,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,v,w]
    rw [sub_eq_add_neg ((m:ℤ)-1-(i.val:ℤ)) (j.val:ℤ),zpow_add₀ hL.ne']
    ring
  rw [hM,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  have hv : 0 < ∏ i, v i := Finset.prod_pos fun i _ => zpow_pos hL _
  have hw : 0 < ∏ i, w i := Finset.prod_pos fun i _ => zpow_pos hL _
  rw [show sign*((∏ i, v i)*(pointWitnessHankel m p t).det*(∏ i, w i)) =
    ((∏ i, v i)*(∏ i, w i))*(sign*(pointWitnessHankel m p t).det) by ring]
  constructor
  · intro h
    have H := neg_pos.mpr h
    rw [← mul_neg] at H
    exact neg_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hv hw)).mp H)
  · intro h
    have H := mul_pos (mul_pos hv hw) (neg_pos.mpr h)
    rw [mul_neg] at H
    exact neg_pos.mp H

/-- A negative signed determinant of the checked sample matrix rules out
every level up to the sample level. This theorem does not assert the
numerical bounds on the actual matrix entries. -/
theorem kernelIntegrationOrder_succ_le_of_pointWitnessHankel {m p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (hneg : kernelMinorSign p * (pointWitnessHankel m p t).det < 0) :
    ((m+1 : ℕ):ℕ∞) ≤ kernelIntegrationOrder p := by
  apply kernelIntegrationOrder_succ_le_of_negative_wronskian hp le_rfl ht
  rwa [wronskian_psi_eq_pointWitnessHankel_det]

#print axioms wronskian_psi_eq_pointWitnessHankel_det
#print axioms kernelIntegrationOrder_succ_le_of_pointWitnessHankel

end Nuttall
