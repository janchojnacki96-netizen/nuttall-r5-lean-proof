import Nuttall.LimitTwoModeCofactorAndreief
import Nuttall.LimitTwoThetaGeronimus
import Nuttall.ShiftedWronskian

/-! Exact signed full-theta omitted-column minors at the sizes used in §7.
The shifted determinant sum is inherited from ShiftedWronskian. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators Topology

/-- An actual full-theta separated moment entry. -/
noncomputable def fullModeSeparatedEntry (k j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Ici t, tailMomentWeight k (s-t) * auxiliarySignedJet j s

/-- At the first fixed deficit the order-zero weight has nonzero
lower endpoint. Keeping this contribution is essential. -/
private theorem fullModeSeparatedEntry_zero_one {t : ℝ} (ht : 0 ≤ t) :
    fullModeSeparatedEntry 0 1 t = 2*psi 1 t := by
  let u := fun s => tailMomentWeight 0 (s-t)
  let v := auxiliarySignedJet 0
  let v' := fun s => -auxiliarySignedJet 1 s
  have hv : Continuous v :=
    (show Differentiable ℝ v from fun s =>
      (auxiliarySignedJet_hasDerivAt 0 s).differentiableAt).continuous
  have hu (s : ℝ) : HasDerivAt u (-1) s := by
    have hfun : u = fun x => 1-(x-t) := by funext x; simp [u, tailMomentWeight]
    rw [hfun]
    exact ((hasDerivAt_id s).sub_const t).const_sub 1
  have hb : Tendsto (u * v) (𝓝[>] t) (𝓝 (v t)) := by
    have hc : Continuous u := (show Differentiable ℝ u from fun s => (hu s).differentiableAt).continuous
    have H := (hc.mul hv).continuousAt (x := t)
    have hz : u t*v t = v t := by simp [u, tailMomentWeight]
    change Tendsto (u * v) (𝓝 t) (𝓝 (u t*v t)) at H
    exact (hz ▸ H).mono_left nhdsWithin_le_nhds
  have hi : IntegrableOn (u * v') (Ioi t) := by
    have E : u * v' = -(fun s => tailMomentWeight 0 (s-t) * auxiliarySignedJet 1 s) := by
      funext s; simp [u,v',Pi.mul_apply]
    rw [E]
    exact ((weight_mul_signedJet_integrable 0 1 ht).mono_set Ioi_subset_Ici_self).neg
  have hj : IntegrableOn v (Ioi t) := by
    simpa only [v,pow_zero,one_mul] using
      (power_mul_signedJet_integrable 0 0 ht).mono_set Ioi_subset_Ici_self
  have hh : IntegrableOn ((fun _ : ℝ => (-1:ℝ)) * v) (Ioi t) := by
    have E : (fun _ : ℝ => (-1:ℝ)) * v = -v := by funext s; simp
    rw [E]
    exact hj.neg
  have H := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun s _ => hu s) (fun s _ => auxiliarySignedJet_hasDerivAt 0 s) hi hh
    hb (weight_mul_signedJet_tendsto_zero 0 0 ht)
  have he : fullModeSeparatedEntry 0 1 t = v t - ∫ s in Ici t, v s := by
    simp only [u,v',mul_neg,neg_one_mul,integral_neg,zero_sub,sub_neg_eq_add] at H
    rw [fullModeSeparatedEntry, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    linarith only [H]
  rw [he]
  simpa only [v, auxiliarySignedJet_zero, tailIntegral] using
    (twice_psi_one_eq_auxiliary_sub_tail t ht).symm

/-- Full-theta separation valid through j=k+1, the level required
for the Q+1 Hankel in the true Geronimus numerator. -/
theorem fullModeSeparatedEntry_eq_twice_tail {k j : ℕ} (hj : j ≤ k+1)
    {t : ℝ} (ht : 0 ≤ t) :
    fullModeSeparatedEntry k j t = 2*psi (k+2-j) t := by
  by_cases hk : j ≤ k
  · rw [fullModeSeparatedEntry, integral_weight_signedJet k j hk ht,
      ← twice_psi_succ_succ_eq_weighted_moment (k-j) t ht,
      show k-j+2 = k+2-j by omega]
  · have jEq : j = k+1 := by omega
    subst j
    clear hj hk
    rw [show k+2-(k+1)=1 by omega]
    induction k with
    | zero => exact fullModeSeparatedEntry_zero_one ht
    | succ k ih =>
      unfold fullModeSeparatedEntry at ih ⊢
      rw [integral_weight_signedJet_succ k (k+1) ht, ih]

/-- Same normalization as the model, with the truly shifted theta moments. -/
theorem modeCofactorShiftScale_eq_theta (P : ℕ) (t : ℝ) :
    modeCofactorShiftScale P t =
      (thetaScale t * Real.exp t)^P * (4*thetaScale t)^(P*(P-1)/2) := by
  unfold modeCofactorShiftScale thetaScale
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  simp only [pow_add, mul_pow, ← Real.exp_nat_mul]
  have E : Real.exp ((P:ℝ)*(5*t)) = Real.exp ((P:ℝ)*(4*t)) * Real.exp ((P:ℝ)*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [E]
  ring

noncomputable def fullModeAugmentedMinorMatrix {P : ℕ} (n : ℕ) (j : Fin (P+1))
    (t : ℝ) : Matrix (Fin P) (Fin P) ℝ :=
  Matrix.of fun i k => psi (n+2-(P-1)+i.val+(j.succAbove k).val) t

noncomputable def fullModeCofactorIntegrand {P : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (P+1)) (u : Fin P → ℝ) : ℝ :=
  shiftedOrthantIntegrand X (fun i _ => shiftedMoment (n+(j.succAbove i).val)) u

noncomputable def fullModeCofactorIntegral {P : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (P+1)) : ℝ :=
  ∫ u, fullModeCofactorIntegrand X n j u ∂positiveOrthant P

/-- Exact full-theta omitted-column analogue of the model Andréief
identity. The permitted derivative level is explicit for each column. -/
theorem fullModeAugmentedMinor_det_eq_signed_integral {P n : ℕ}
    (hn : P-1 ≤ n+2) (j : Fin (P+1))
    (havail : ∀ i : Fin P, P-1 ≤ n+(j.succAbove i).val+1)
    {t : ℝ} (ht : 0 ≤ t) :
    (P.factorial : ℝ) * ((2:ℝ)^P *
      ((-1:ℝ)^(P*(P-1)/2) * (fullModeAugmentedMinorMatrix n j t).det)) =
      modeCofactorShiftScale P t * fullModeCofactorIntegral (thetaScale t) n j := by
  let A := fullModeAugmentedMinorMatrix n j t
  let R := Aᵀ.submatrix id Fin.revPerm
  let M := Matrix.of (fun (i k : Fin P) =>
    fullModeSeparatedEntry (n+(j.succAbove i).val) k.val t)
  have hs : (((Equiv.Perm.sign (@Fin.revPerm P) : ℤˣ) : ℤ) : ℝ) = (-1:ℝ)^(P*(P-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]
  have hdet : R.det = (-1:ℝ)^(P*(P-1)/2) * A.det := by
    unfold R
    rw [Matrix.det_permute', Matrix.det_transpose, hs]
  have hM : M = (2:ℝ) • R := by
    ext i k
    have hk := k.isLt
    have hindex : n+(j.succAbove i).val+2-k.val =
        n+2-(P-1)+(k.rev).val+(j.succAbove i).val := by rw [Fin.val_rev]; omega
    have hkavail : k.val ≤ n+(j.succAbove i).val+1 := by have H := havail i; omega
    simp only [M, A, R, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, fullModeAugmentedMinorMatrix, Fin.revPerm_apply, id_eq, smul_eq_mul]
    rw [fullModeSeparatedEntry_eq_twice_tail hkavail ht, hindex]
  let f (i : Fin P) (s : ℝ) := tailMomentWeight (n+(j.succAbove i).val) (s-t)
  let g (i : Fin P) (s : ℝ) := auxiliarySignedJet i.val s
  have H := Literature.andreief (volume.restrict (Ici t)) f g
    (fun i k => weight_mul_signedJet_integrable (n+(j.succAbove i).val) k.val ht)
  change (P.factorial:ℝ)*M.det = _ at H
  unfold f g at H
  rw [hM, Matrix.det_smul, Fintype.card_fin, hdet, andreief_integral_eq_shifted _ ht,
    ← modeCofactorShiftScale_eq_theta] at H
  exact H

theorem thetaShiftedMoment_minor_eq_fullAugmented {P : ℕ} (hP : 0 < P)
    (j : Fin (P+1)) (t : ℝ) :
    (shiftedMomentMatrix (thetaMoment t) (P+1)).submatrix Fin.succ j.succAbove =
      fullModeAugmentedMinorMatrix P j t := by
  ext i k
  change psi (i.val+1+1+(j.succAbove k).val+1) t =
    psi (P+2-(P-1)+i.val+(j.succAbove k).val) t
  exact congrArg (fun m => psi m t) (by omega)

/-- Exact full-theta minor for each physical inverse-column coordinate:
the model and true theta have literally the same prefactor. -/
theorem thetaShiftedMoment_minor_det_eq_signed_integral {P : ℕ} (hP : 0 < P)
    (j : Fin (P+1)) {t : ℝ} (ht : 0 ≤ t) :
    (P.factorial : ℝ) * ((2:ℝ)^P * ((-1:ℝ)^(P*(P-1)/2) *
      ((shiftedMomentMatrix (thetaMoment t) (P+1)).submatrix Fin.succ j.succAbove).det)) =
      modeCofactorShiftScale P t * fullModeCofactorIntegral (thetaScale t) P j := by
  rw [thetaShiftedMoment_minor_eq_fullAugmented hP]
  exact fullModeAugmentedMinor_det_eq_signed_integral (by omega) j (by intro i; omega) ht

/-- Numerator and denominator of the true Geronimus scalar are both
covered through their exact physical levels, including the first deficit. -/
theorem thetaMoment_hankel_det_eq_full_integral {P n a : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hn : P-1 ≤ n+2) (ha : n+2-(P-1)=a) :
    (P.factorial : ℝ) * ((2:ℝ)^P * ((-1:ℝ)^(P*(P-1)/2) *
      (Matrix.of fun i j : Fin P => thetaMoment t (i.val+j.val+a)).det)) =
      modeCofactorShiftScale P t * fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) := by
  have E : (Matrix.of fun i j : Fin P => thetaMoment t (i.val+j.val+a)) =
      fullModeAugmentedMinorMatrix n (0 : Fin (P+1)) t := by
    ext i k
    simp only [thetaMoment, fullModeAugmentedMinorMatrix, Matrix.of_apply,
      Fin.succAbove_zero, Fin.val_succ, ha]
    exact congrArg (fun m => psi m t) (by omega)
  rw [E]
  exact fullModeAugmentedMinor_det_eq_signed_integral hn (0 : Fin (P+1))
    (fun i => by simp only [Fin.succAbove_zero, Fin.val_succ]; omega) ht

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.fullModeSeparatedEntry_eq_twice_tail
#print axioms Nuttall.LimitTwo.thetaShiftedMoment_minor_det_eq_signed_integral
#print axioms Nuttall.LimitTwo.thetaMoment_hankel_det_eq_full_integral
