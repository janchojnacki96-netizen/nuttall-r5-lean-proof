import Nuttall.DeficitILargeOrthant
import Nuttall.DeficitIRegionCoverage
import Nuttall.ShiftedWronskian
import Nuttall.PsiHankelJets

namespace Nuttall.DeficitI

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Integrating one signed auxiliary derivative. -/
private theorem integral_auxiliary_jet_succ
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici t, auxiliarySignedJet (j+1) s) =
      auxiliarySignedJet j t := by

  have hi :
      IntegrableOn (auxiliarySignedJet (j+1))
        (Ici t) := by
    simpa only [pow_zero, one_mul] using
      power_mul_signedJet_integrable 0 (j+1) ht

  have hlim :
      Tendsto (auxiliarySignedJet j)
        atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      power_mul_signedJet_tendsto_zero 0 j ht

  have h :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s _ => auxiliarySignedJet_hasDerivAt j s)
      ((hi.mono_set Ioi_subset_Ici_self).neg)
      hlim

  rw [integral_neg, zero_sub, neg_inj] at h

  simpa only [integral_Ici_eq_integral_Ioi] using h

/-- The nonzero boundary term at weight index zero.

    This is the missing case in the old restricted
    integral_weight_signedJet identity.
-/
private theorem integral_weight_zero_jet_succ
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ici t,
      tailMomentWeight 0 (s-t) *
        auxiliarySignedJet (j+1) s) =
      auxiliarySignedJet j t -
        ∫ s in Ici t, auxiliarySignedJet j s := by

  let f (s : ℝ) :=
    tailMomentWeight 0 (s-t) *
      auxiliarySignedJet j s

  have hW (s : ℝ) :
      tailMomentWeight 0 (s-t) = 1-(s-t) := by
    simp [tailMomentWeight]

  have hd (s : ℝ) :
      HasDerivAt f
        (-auxiliarySignedJet j s -
          tailMomentWeight 0 (s-t) *
            auxiliarySignedJet (j+1) s) s := by

    have hw :
        HasDerivAt
          (fun x => tailMomentWeight 0 (x-t))
          (-1) s := by
      simp_rw [hW]
      exact
        ((hasDerivAt_id s).sub_const t).const_sub 1

    convert
      hw.mul (auxiliarySignedJet_hasDerivAt j s)
        using 1 <;> ring

  have hiA :
      IntegrableOn (auxiliarySignedJet j)
        (Ioi t) := by
    have H := power_mul_signedJet_integrable 0 j ht
    simpa only [pow_zero, one_mul] using
      H.mono_set Ioi_subset_Ici_self

  have hiW :
      IntegrableOn
        (fun s => tailMomentWeight 0 (s-t) *
          auxiliarySignedJet (j+1) s)
        (Ioi t) :=
    (weight_mul_signedJet_integrable
      0 (j+1) ht).mono_set Ioi_subset_Ici_self

  have hlim : Tendsto f atTop (𝓝 0) :=
    weight_mul_signedJet_tendsto_zero 0 j ht

  have h :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun s _ => hd s)
      (hiA.neg.sub hiW) hlim

  have hb : f t = auxiliarySignedJet j t := by
    simp [f,tailMomentWeight]

  have hsub := integral_sub hiA.neg hiW
  simp only [Pi.neg_apply] at hsub
  rw [hb, zero_sub, hsub, integral_neg] at h

  simp only [integral_Ici_eq_integral_Ioi]
  linarith only [h]

/-- All derivatives of the original theta kernel
    are differences of two auxiliary signed jets. -/
private theorem phi_jet_formula
    (d : ℕ) (t : ℝ) :
    iteratedDeriv d (psi 0) t =
      (-1:ℝ)^d *
        (auxiliarySignedJet (d+1) t -
          auxiliarySignedJet d t)/2 := by

  induction d generalizing t with
  | zero =>
    have h0 :
        auxiliarySignedJet 0 = auxiliaryTheta :=
      funext auxiliarySignedJet_zero

    have h := (auxiliarySignedJet_hasDerivAt 0 t).deriv

    rw [h0, (auxiliaryTheta_hasDerivAt t).deriv] at h

    simp only [iteratedDeriv_zero, pow_zero, one_mul,
      auxiliarySignedJet_zero, psi]

    linarith only [h]

  | succ d ih =>
    have hfun :
        iteratedDeriv d (psi 0) =
          fun s => (-1:ℝ)^d *
            (auxiliarySignedJet (d+1) s -
              auxiliarySignedJet d s)/2 :=
      funext ih

    have hd :=
      (((auxiliarySignedJet_hasDerivAt (d+1) t).sub
        (auxiliarySignedJet_hasDerivAt d t)).const_mul
          ((-1:ℝ)^d)).div_const (2:ℝ)

    simp only [Pi.sub_apply] at hd
    rw [iteratedDeriv_succ, hfun, hd.deriv, pow_succ]
    ring

/-- Identify the exact boundary contribution with
    a derivative of psi 1. -/
private theorem twice_signed_psi_one
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    2*((-1:ℝ)^j * iteratedDeriv j (psi 1) t) =
      auxiliarySignedJet j t -
        ∫ s in Ici t, auxiliarySignedJet j s := by

  cases j with
  | zero =>
    simpa only [pow_zero, one_mul, iteratedDeriv_zero,
      auxiliarySignedJet_zero, tailIntegral] using
      twice_psi_one_eq_auxiliary_sub_tail t ht

  | succ d =>
    rw [integral_auxiliary_jet_succ d ht,
      iteratedDeriv_succ_psi_succ 0 d t,
      phi_jet_formula d t, pow_succ]

    have hsign :
        (-1:ℝ)^d * (-1:ℝ)^d = 1 := by
      rw [← mul_pow]
      norm_num

    calc
      _ = ((-1:ℝ)^d * (-1:ℝ)^d) *
          (auxiliarySignedJet (d+1) t -
            auxiliarySignedJet d t) := by ring
      _ = _ := by rw [hsign, one_mul]

/-- Full separated entry identity, with no restriction
    on the derivative index j relative to k.
-/
theorem fullModeSeparatedEntry_eq_signed_jet
    (k j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in Ici t,
      tailMomentWeight k (s-t) *
        auxiliarySignedJet j s) =
      2*((-1:ℝ)^j *
        iteratedDeriv j (psi (k+2)) t) := by

  induction j generalizing k with
  | zero =>
    simpa only [pow_zero, one_mul, iteratedDeriv_zero,
      auxiliarySignedJet_zero] using
      (twice_psi_succ_succ_eq_weighted_moment
        k t ht).symm

  | succ j ih =>
    cases k with
    | zero =>
      change
        (∫ s in Ici t,
          tailMomentWeight 0 (s-t) *
            auxiliarySignedJet (j+1) s) =
        2*((-1:ℝ)^(j+1) *
          iteratedDeriv (j+1) (psi (1+1)) t)

      rw [integral_weight_zero_jet_succ j ht,
        ← twice_signed_psi_one j ht,
        iteratedDeriv_succ_psi_succ 1 j t,
        pow_succ]
      ring

    | succ k =>
      change
        (∫ s in Ici t,
          tailMomentWeight (k+1) (s-t) *
            auxiliarySignedJet (j+1) s) =
        2*((-1:ℝ)^(j+1) *
          iteratedDeriv (j+1)
            (psi ((k+2)+1)) t)

      rw [integral_weight_signedJet_succ k j ht,
        ih k,
        iteratedDeriv_succ_psi_succ (k+2) j t,
        pow_succ]
      ring

/-- Shifting integration level and signed derivative
    order together leaves the entry unchanged. -/
private theorem signed_jet_shift
    (a r j : ℕ) (t : ℝ) :
    (-1:ℝ)^(r+j) *
      iteratedDeriv (r+j) (psi (a+r)) t =
    (-1:ℝ)^j *
      iteratedDeriv j (psi a) t := by

  induction r with
  | zero => simp
  | succ r ih =>
    change
      (-1:ℝ)^(r+1+j) *
        iteratedDeriv (r+1+j)
          (psi (a+(r+1))) t = _

    rw [show r+1+j = (r+j)+1 by omega,
      show a+(r+1) = (a+r)+1 by omega,
      iteratedDeriv_succ_psi_succ,
      pow_succ]

    calc
      _ = (-1:ℝ)^(r+j) *
          iteratedDeriv (r+j) (psi (a+r)) t :=
        by ring
      _ = _ := ih

/-- Extended D1 separated determinant identity.

    Only p-1+2 ≤ m is required.
-/
theorem twice_pow_signed_wronskian_eq_separated_moments_extended
    {p m : ℕ}
    (hp : 1 ≤ p)
    (hm : p-1+2 ≤ m)
    (t : ℝ) (ht : 0 ≤ t) :
    (2:ℝ)^p *
      ((-1:ℝ)^(p*(p-1)/2) *
        wronskian (psi m) p t) =
    (Matrix.of (fun i j : Fin p =>
      ∫ s in Ici t,
        tailMomentWeight
          (m-(p-1)+i.val-2) (s-t) *
        auxiliarySignedJet j.val s)).det := by

  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j =>
      iteratedDeriv (i.val+j.val) (psi m) t

  let B : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j =>
      (-1:ℝ)^(i.val+j.val)*A i j

  have hB : B.det = wronskian (psi m) p t :=
    det_remove_entry_signs A

  have hsign :
      (((Equiv.Perm.sign
          (@Fin.revPerm p) : ℤˣ) : ℤ) : ℝ) =
        (-1:ℝ)^(p*(p-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]

  have hrev :
      (B.submatrix Fin.revPerm id).det =
        (-1:ℝ)^(p*(p-1)/2) *
          wronskian (psi m) p t := by
    rw [Matrix.det_permute, hsign, hB]

  have hscale :
      (2:ℝ)^p *
        (B.submatrix Fin.revPerm id).det =
      ((2:ℝ) • (B.submatrix Fin.revPerm id)).det :=
    by rw [Matrix.det_smul, Fintype.card_fin]

  rw [← hrev, hscale]

  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j

  simp only [Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply, Fin.revPerm_apply,
    id_eq, B, A, Matrix.of_apply]

  let k := m-(p-1)+i.val-2

  have hidx : k+2+i.rev.val = m := by
    dsimp [k]
    have hi := i.isLt
    omega

  have hs :=
    signed_jet_shift (k+2) i.rev.val j.val t

  rw [hidx] at hs

  change
    2*((-1:ℝ)^(i.rev.val+j.val) *
      iteratedDeriv (i.rev.val+j.val) (psi m) t) =
    ∫ s in Ici t,
      tailMomentWeight k (s-t) *
        auxiliarySignedJet j.val s

  rw [fullModeSeparatedEntry_eq_signed_jet
    k j.val t ht, hs]

/-- Full large-region input, using the already
    compiled signed orthant positivity theorem.
-/
theorem large_region_1400 :
    LargeRegionInput 1400 := by
  unfold LargeRegionInput

  filter_upwards
    [eventually_ge_atTop (12:ℕ)]
    with q hq

  intro p hp hrank t ht hX

  exact large_signed_wronskian_pos_of_sep
    hq hp hrank ht hX
    (twice_pow_signed_wronskian_eq_separated_moments_extended
      hp (by omega) t ht)

#print axioms fullModeSeparatedEntry_eq_signed_jet
#print axioms twice_pow_signed_wronskian_eq_separated_moments_extended
#print axioms large_region_1400

end Nuttall.DeficitI
