import Nuttall.LimitTwoOperatorCoefficients
import Nuttall.LimitTwoThetaGeronimus

/-! Exact identification of the critical derivative with its §7 moment correction. -/
namespace Nuttall.LimitTwo

open Matrix

private theorem hankelJet_two_mul_entry (q : ℕ) (t : ℝ) (i j : Fin q) :
    hankelJet q (psi (2*q)) t i j =
      (-1 : ℝ)^(i.val+j.val) * shiftedMomentMatrix (fun k => psi (k+1) t) q i.rev j.rev := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [hankelJet, Matrix.of_apply, shiftedMomentMatrix]
  rw [iteratedDeriv_psi (by omega)]
  congr 2
  simp only [Fin.rev]
  omega

private theorem hankelJetNext_two_mul_entry (q : ℕ) (t : ℝ) (i : Fin q) :
    hankelJetNext q (psi (2*q)) t i = (-1 : ℝ)^(q+i.val) * psi (i.rev.val+1) t := by
  have hi := i.isLt
  simp only [hankelJetNext]
  rw [iteratedDeriv_psi (by omega), Nat.add_comm i.val q]
  congr 2
  simp only [Fin.rev]
  omega

private theorem signed_border_solution (q : ℕ) (t : ℝ)
    (hH : wronskian (psi (2*q)) q t ≠ 0)
    (hA : (shiftedMomentMatrix (fun k => psi (k+1) t) q).det ≠ 0) :
    (hankelJet q (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext q (psi (2*q)) t =
      fun i : Fin q => (-1 : ℝ)^(q+i.val) * borderVector (fun k => psi (k+1) t) q i.rev := by
  let H := hankelJet q (psi (2*q)) t
  have hU : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  apply (Matrix.mulVec_injective_iff_isUnit (A := H)).mpr ((Matrix.isUnit_iff_isUnit_det H).mpr hU)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  funext i
  rw [hankelJetNext_two_mul_entry]
  change _ = ∑ j : Fin q, H i j * ((-1 : ℝ)^(q+j.val) * _)
  have hc := borderVector_equations (fun k => psi (k+1) t) q hA i.rev.val i.rev.isLt
  change (∑ j : Fin q, shiftedMomentMatrix (fun k => psi (k+1) t) q i.rev j *
      borderVector (fun k => psi (k+1) t) q j) = psi (i.rev.val+1) t at hc
  calc
    _ = (-1 : ℝ)^(q+i.val) * ∑ j : Fin q,
        shiftedMomentMatrix (fun k => psi (k+1) t) q i.rev j *
          borderVector (fun k => psi (k+1) t) q j := by rw [hc]
    _ = _ := by
      rw [Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
      apply Finset.sum_congr rfl
      intro j _
      change (-1 : ℝ)^(q+i.val) *
        (shiftedMomentMatrix (fun k => psi (k+1) t) q i.rev j.rev *
          borderVector (fun k => psi (k+1) t) q j.rev) =
        hankelJet q (psi (2*q)) t i j * _
      rw [hankelJet_two_mul_entry, pow_add _ i.val j.val, pow_add _ q j.val, pow_add _ q i.val]
      have hp : ((-1 : ℝ)^j.val)^2 = 1 := by rw [← pow_mul]; simp
      calc
        _ = ((-1 : ℝ)^j.val)^2 *
            (((-1 : ℝ)^q * (-1 : ℝ)^i.val) *
              (shiftedMomentMatrix (fun k => psi (k+1) t) q i.rev j.rev *
                borderVector (fun k => psi (k+1) t) q j.rev)) := by rw [hp, one_mul]
        _ = _ := by ring

/-- Formula (7.1) with no negative derivative or moment indices. The
coefficients are evaluated at the base point, not differentiated. -/
theorem criticalFamily_eq_border_correction (q a : ℕ) (t : ℝ)
    (hH : wronskian (psi (2*q)) q t ≠ 0)
    (hA : (shiftedMomentMatrix (fun k => psi (k+1) t) q).det ≠ 0) :
    criticalFamily (2*q) q a t = iteratedDeriv a (psi 0) t -
      ∑ j : Fin q, borderVector (fun k => psi (k+1) t) q j *
        iteratedDeriv a (psi (j.val+1)) t := by
  have hh (k : ℕ) (hk : k ≤ 2*q) :
      iteratedDeriv a (iteratedDeriv k (psi (2*q))) t =
        (-1 : ℝ)^k * iteratedDeriv a (psi (2*q-k)) t := by
    rw [show iteratedDeriv k (psi (2*q)) =
      (fun x => (-1 : ℝ)^k * psi (2*q-k) x) from funext (iteratedDeriv_psi hk)]
    exact iteratedDeriv_const_mul_field _ _
  have hcomp (k l : ℕ) :
      iteratedDeriv k (iteratedDeriv l (psi (2*q))) =
        iteratedDeriv (k+l) (psi (2*q)) := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [criticalFamily, jetOp_monic_coefficients _ _ _ _ hH, signed_border_solution q t hH hA]
  simp only [hcomp]
  rw [show q+(q+a) = a+2*q by omega, ← hcomp, hh (2*q) (by omega)]
  simp only [Nat.sub_self, pow_mul, neg_one_sq, one_pow, one_mul]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  rw [show i.val+(q+a) = a+(q+i.val) by omega, ← hcomp, hh (q+i.val) (by omega)]
  change _ = borderVector (fun k => psi (k+1) t) q i.rev * iteratedDeriv a (psi (i.rev.val+1)) t
  have hk : 2*q-(q+i.val) = i.rev.val+1 := by simp only [Fin.rev]; omega
  rw [hk]
  have hp : ((-1 : ℝ)^(q+i.val))^2 = 1 := by rw [← pow_mul]; simp
  calc
    _ = ((-1 : ℝ)^(q+i.val))^2 * (borderVector (fun k => psi (k+1) t) q i.rev *
        iteratedDeriv a (psi (i.rev.val+1)) t) := by ring
    _ = _ := by rw [hp, one_mul]

/-- The coefficient of z^(q-j-1) in the monic critical symbol is
(-1)^j times the jth border coefficient, as in (7.1). -/
theorem criticalSymbol_reversed_coefficient (q : ℕ) (t : ℝ)
    (hH : wronskian (psi (2*q)) q t ≠ 0) (j : Fin q) :
    -((hankelJet q (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext q (psi (2*q)) t) j.rev =
      (-1 : ℝ)^j.val * borderVector (thetaMoment t) q j := by
  have hA : (shiftedMomentMatrix (thetaMoment t) q).det ≠ 0 := by
    rwa [thetaShiftedMoment_det]
  rw [signed_border_solution q t hH hA]
  simp only [Fin.rev_rev]
  have hj := j.isLt
  have hk : q+j.rev.val = 2*j.rev.val+(j.val+1) := by
    simp only [Fin.rev]
    omega
  rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]
  unfold thetaMoment
  ring

theorem criticalFamily_eq_border_correction_of_reverseSignRegular {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hqr : q < r) (a : ℕ)
    {t : ℝ} (ht : 0 < t) :
    criticalFamily (2*q) q a t = iteratedDeriv a (psi 0) t -
      ∑ j : Fin q, borderVector (thetaMoment t) q j * iteratedDeriv a (psi (j.val+1)) t := by
  have hn := (mul_ne_zero_iff.mp
    (signed_wronskian_psi_of_reverseSignRegular hRR (by omega) hqr ht).ne').2
  exact criticalFamily_eq_border_correction q a t hn (by
    change (shiftedMomentMatrix (thetaMoment t) q).det ≠ 0
    rwa [thetaShiftedMoment_det])

#print axioms criticalSymbol_reversed_coefficient
#print axioms criticalFamily_eq_border_correction_of_reverseSignRegular
#print axioms criticalFamily_eq_border_correction
end Nuttall.LimitTwo
