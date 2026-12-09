import Nuttall.LimitTwoMomentCondensation
import Nuttall.LimitTwoThetaGeronimus
import Nuttall.LimitTwoHankelConfluence
import Nuttall.LimitTwoDiscreteConcavity

/-! The full theta side of (6.2), with no division by a possible zero. -/
namespace Nuttall.LimitTwo

/-- The Hankel orientation has square one. -/
theorem kSign_sq (n : ℕ) : kernelMinorSign n ^ 2 = 1 := by
  unfold kernelMinorSign
  rw [← pow_mul]
  simp

private theorem kSign_succ (n : ℕ) :
    kernelMinorSign (n+1) = (-1 : ℝ)^n * kernelMinorSign n := by
  unfold kernelMinorSign
  simp only [← Nat.choose_two_right]
  rw [show (n+1).choose 2 = n + n.choose 2 by simp [Nat.choose_succ_succ' n 1], pow_add]

/-- Neighboring Hankel orientations in the Toda relation have product −1. -/
theorem kSign_adjacent_mul (k : ℕ) :
    kernelMinorSign k * kernelMinorSign (k+2) = -1 := by
  rw [kSign_succ (k+1), kSign_succ k, pow_succ]
  calc
    _ = - (((-1 : ℝ)^k)^2 * kernelMinorSign k ^ 2) := by ring
    _ = -1 := by rw [← pow_mul, kSign_sq]; simp

private theorem psiMoment_succ_det (k s : ℕ) (t : ℝ) :
    (psiMomentBlock (k+1) s t).det = wronskian (psi (s+2*k)) (k+1) t := by
  rw [psiMomentBlock_det, show k+1-1 = k by omega]

private theorem psiMoment_center_det (k s : ℕ) (t : ℝ) :
    (psiMomentBlock k (s+2) t).det = wronskian (psi (s+2*k)) k t := by
  rw [psiMomentBlock_det]
  cases k with
  | zero => simp [wronskian]
  | succ k => rw [show s+2+2*(k+1-1) = s+2*(k+1) by omega]

/-- Signed Desnanot–Jacobi for successive integration levels. -/
theorem signedThetaHankel_condensation (k s : ℕ) (t : ℝ)
    (h : wronskian (psi (s+2*k)) k t ≠ 0) :
    signedThetaHankel (k+1) (s+2*k+1) t ^ 2 -
      signedThetaHankel (k+1) (s+2*k) t *
        signedThetaHankel (k+1) (s+2*k+2) t =
      signedThetaHankel k (s+2*k) t * signedThetaHankel (k+2) (s+2*k+2) t := by
  have E := psiMomentBlock_condensation k s t (by rwa [psiMoment_center_det])
  rw [psiMoment_center_det, psiMoment_succ_det (k+1), psiMoment_succ_det k s,
    psiMoment_succ_det k (s+2), psiMoment_succ_det k (s+1),
    show s+2*(k+1) = s+2*k+2 by omega, show s+2+2*k = s+2*k+2 by omega,
    show s+1+2*k = s+2*k+1 by omega] at E
  simp only [signedThetaHankel, mul_pow, kSign_sq, one_mul]
  calc
    _ = wronskian (psi (s+2*k+1)) (k+1) t ^ 2 -
        kernelMinorSign (k+1)^2 * (wronskian (psi (s+2*k)) (k+1) t *
          wronskian (psi (s+2*k+2)) (k+1) t) := by ring
    _ = - (wronskian (psi (s+2*k)) k t * wronskian (psi (s+2*k+2)) (k+2) t) := by
      rw [kSign_sq, one_mul]
      linarith
    _ = _ := by
      calc
        _ = (kernelMinorSign k * kernelMinorSign (k+2)) *
                (wronskian (psi (s+2*k)) k t * wronskian (psi (s+2*k+2)) (k+2) t) := by
          rw [kSign_adjacent_mul, neg_one_mul]
        _ = _ := by ring

/-- Only the inner minor needs strictness. The outer one can have
order exactly r, where RR supplies only a weak inequality. -/
theorem signedThetaHankel_logConcave_of_rr {k s r : ℕ}
    (hRR : reverseSignRegular (psi (s+2*k)) r) (hr : k+2 ≤ r)
    {t : ℝ} (ht : 0 < t) :
    signedThetaHankel (k+1) (s+2*k) t * signedThetaHankel (k+1) (s+2*k+2) t ≤
      signedThetaHankel (k+1) (s+2*k+1) t^2 := by
  have hinner : 0 < signedThetaHankel k (s+2*k) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht
  have hbase := (mul_ne_zero_iff.mp hinner.ne').2
  have hRR' : reverseSignRegular (psi (s+2*k+2)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have houter : 0 ≤ signedThetaHankel (k+2) (s+2*k+2) t :=
    signed_hankel_nonneg_of_ordered_nodes _ ht _ (fun n => (contDiff_psi _).of_le (by simp))
      (fun x hx hp => hRR' (k+2) (by omega) hr x x hx hx hp hp)
  exact sub_nonneg.mp ((signedThetaHankel_condensation k s t hbase).symm ▸
    mul_nonneg hinner.le houter)

/-- The h=2 case of (6.2), with p=k+1, in multiplicative form.
The h=1 case is directly the preceding adjacent-minor inequality. -/
theorem signedThetaHankel_extrapolate_two_of_rr {k r : ℕ}
    (hRR : reverseSignRegular (psi (2*k)) r) (hr : k+2 ≤ r)
    {t : ℝ} (ht : 0 < t) :
    signedThetaHankel (k+1) (2*k) t * signedThetaHankel (k+1) (2*k+3) t^2 ≤
      signedThetaHankel (k+1) (2*k+2) t^3 := by
  have hRR1 : reverseSignRegular (psi (2*k+1)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have hRR2 : reverseSignRegular (psi (2*k+2)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have hRR3 : reverseSignRegular (psi (2*k+3)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have h₁ := signedThetaHankel_logConcave_of_rr (k := k) (s := 0)
    (by simpa using hRR) hr ht
  have h₂ := signedThetaHankel_logConcave_of_rr (k := k) (s := 1)
    (by rwa [Nat.add_comm 1]) hr ht
  have hb : 0 < signedThetaHankel (k+1) (2*k+1) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR1 (by omega) (by omega) ht
  have hc : 0 < signedThetaHankel (k+1) (2*k+2) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR2 (by omega) (by omega) ht
  have hd : 0 < signedThetaHankel (k+1) (2*k+3) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR3 (by omega) (by omega) ht
  apply two_step_extrapolation_mul hc hb.le hd.le (by simpa using h₁)
  rwa [show 1+2*k = 2*k+1 by omega,
    show 2*k+1+2 = 2*k+3 by omega,
    show 2*k+1+1 = 2*k+2 by omega] at h₂

#print axioms signedThetaHankel_condensation
#print axioms signedThetaHankel_logConcave_of_rr
#print axioms signedThetaHankel_extrapolate_two_of_rr
end Nuttall.LimitTwo
