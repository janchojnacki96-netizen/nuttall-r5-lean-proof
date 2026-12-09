import Nuttall.LimitTwoActualSignedCube
import Nuttall.LimitTwoModeCofactorSigns

/-! The two normalized inverse columns required by §7.4 have the
actual factorial bound. This doesn't supply the separate scalar
estimate for the Geronimus correction. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix
open scoped Topology

private theorem thetaShiftedMoment_minor_det_eq_scaled_integral {p : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t) :
    ((shiftedMomentMatrix (thetaMoment t) (p+1)).submatrix Fin.succ j.succAbove).det =
      (modeCofactorShiftScale p t /
        ((p.factorial : ℝ) * (2 : ℝ)^p * (-1 : ℝ)^(p*(p-1)/2))) *
          fullModeCofactorIntegral (thetaScale t) p j := by
  have H := thetaShiftedMoment_minor_det_eq_signed_integral hp j ht
  rw [div_mul_eq_mul_div]
  refine (eq_div_iff (by positivity : (p.factorial : ℝ) * (2:ℝ)^p *
       (-1 : ℝ)^(p*(p-1)/2) ≠ 0)).mpr ?_
  convert H using 1
  ring

/-- The normalized true theta inverse-column coordinate is the signed
cofactor integral ratio; the two prefactors cancel exactly. -/
theorem thetaFirstInverseColumn_ratio_eq_signed_integrals {p : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t)
    (hdet : (shiftedMomentMatrix (thetaMoment t) (p+1)).det ≠ 0)
    (hbase : fullModeCofactorIntegral (thetaScale t) p (0 : Fin (p+1)) ≠ 0) :
    firstInverseColumn (thetaMoment t) (p+1) j /
      firstInverseColumn (thetaMoment t) (p+1) 0 =
      (-1 : ℝ)^j.val * fullModeCofactorIntegral (thetaScale t) p j /
        fullModeCofactorIntegral (thetaScale t) p (0 : Fin (p+1)) := by
  let c := modeCofactorShiftScale p t /
        ((p.factorial : ℝ) * (2 : ℝ)^p * (-1 : ℝ)^(p*(p-1)/2))
  have hc : c ≠ 0 := by
    unfold c
    have H := modeCofactorShiftScale_pos p t
    positivity
  simp_rw [firstInverseColumn_eq_cofactor _ _ hdet,
    thetaShiftedMoment_minor_det_eq_scaled_integral hp _ ht]
  simp only [Fin.val_zero, pow_zero, one_mul]
  change ((-1 : ℝ)^j.val * (c * fullModeCofactorIntegral _ p j) /
    (shiftedMomentMatrix (thetaMoment t) (p+1)).det) /
      (c * fullModeCofactorIntegral _ p 0 / (shiftedMomentMatrix (thetaMoment t) (p+1)).det) = _
  field_simp [hc, hdet, hbase]

/-- §7.4 inverse-column component: a genuine eventual normalized
factorial envelope for the full theta on every fixed positive
compact t-range. The stated non-singularity is exactly the
matrix requirement for taking the inverse. -/
theorem thetaInverseColumn_factorial_bound_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      (shiftedMomentMatrix (thetaMoment t) ((Q-1)+1)).det ≠ 0 →
      ∀ j : Fin ((Q-1)+1),
        |firstInverseColumn (thetaMoment t) ((Q-1)+1) j /
          firstInverseColumn (thetaMoment t) ((Q-1)+1) 0| ≤
          (168*(Real.exp 104000)^2)*(Q:ℝ) *
            (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j.val / (j.val.factorial:ℝ) := by
  filter_upwards [eventually_ge_atTop (3:ℕ), eventually_actual_cofactor_integral_ratios_le,
    firstMode_matrix_bounds_eventually_compact T, firstMode_matrix_initial_signs_eventually_compact T]
    with Q hQ hRat hBound hModel
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show Q ≠ 0 by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  intro t ht hθ j
  simp only [Nat.succ_eq_add_one, show n+1+1-1+1=n+1+1 by omega] at *
  have hX : Real.pi ≤ thetaScale t := by
    unfold thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hM := (hModel (by omega) t ht).1
  have hR := hRat n (n+1) (by omega) (by omega) (by omega) _ hX j
  have hR₀ := hRat n (n+1) (by omega) (by omega) (by omega) _ hX 0
  have hModelB := (hBound t ht).1 j hM
  have hm := firstModeFirstInverseColumn_ratio_eq_signed_integrals (p := n+1)
    (by omega) j ht.1 hM hR₀.2.1.ne'
  have hf := thetaFirstInverseColumn_ratio_eq_signed_integrals (p := n+1)
    (by omega) j ht.1 hθ hR₀.1.ne'
  have hmf : 0 < modeCofactorIntegral (thetaScale t) (n+1) j /
      modeCofactorIntegral (thetaScale t) (n+1) (0 : Fin (n+2)) :=
    div_pos hR.2.1 hR₀.2.1
  have hff : 0 < fullModeCofactorIntegral (thetaScale t) (n+1) j /
      fullModeCofactorIntegral (thetaScale t) (n+1) (0 : Fin (n+2)) :=
    div_pos hR.1 hR₀.1
  change |firstInverseColumn (firstModeMoment t) (n+1+1) j /
    firstInverseColumn (firstModeMoment t) (n+1+1) 0| ≤ _ at hModelB
  change |firstInverseColumn (thetaMoment t) (n+1+1) j /
    firstInverseColumn (thetaMoment t) (n+1+1) 0| ≤ _
  rw [hm, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hModelB
  have hmpos : 0 < modeCofactorIntegral (Real.pi*Real.exp (4*t)) (n+1) j /
      modeCofactorIntegral (Real.pi*Real.exp (4*t)) (n+1) (0 : Fin (n+2)) := hmf
  rw [abs_of_pos hmpos] at hModelB
  rw [hf, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hff]
  refine hR.2.2.trans ((mul_le_mul_of_nonneg_left hModelB (by positivity)).trans_eq ?_)
  ring

/-- Same factorial envelope with the inverse dimension used directly. -/
theorem thetaInverseColumn_factorial_bound_at_dimension (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (hQ₀ : 0 < Q), ∀ t ∈ Icc (0:ℝ) T,
      (shiftedMomentMatrix (thetaMoment t) Q).det ≠ 0 →
      ∀ j : Fin Q,
        |firstInverseColumn (thetaMoment t) Q j /
          firstInverseColumn (thetaMoment t) Q ⟨0,hQ₀⟩| ≤
          (168*(Real.exp 104000)^2)*(Q:ℝ) *
            (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j.val / (j.val.factorial:ℝ) := by
  filter_upwards [thetaInverseColumn_factorial_bound_eventually_compact T,
    eventually_ge_atTop (1:ℕ)] with Q H hQ
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show Q ≠ 0 by omega)
  intro hQ₀
  exact H

private theorem thetaMatrix_and_zero_ne_of_rr {q r : ℕ} (hq : 0 < q)
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q < r) {t : ℝ} (ht : 0 < t) :
    (shiftedMomentMatrix (thetaMoment t) q).det ≠ 0 ∧ firstInverseColumn (thetaMoment t) q ⟨0,hq⟩ ≠ 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have H := thetaFirstInverseColumn_zero hRR hr ht
  constructor
  · rw [thetaShiftedMoment_det]
    exact (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRR (by omega) hr ht).ne').2
  · change firstInverseColumn (thetaMoment t) (p+1) (0 : Fin (p+1)) ≠ 0
    rw [H.1]
    exact mul_ne_zero (by positivity) H.2.ne'

noncomputable def thetaColumnAmplitude (q : ℕ) : ℝ := (336*(Real.exp 104000)^2)*(q:ℝ)
noncomputable def thetaColumnScale (q : ℕ) : ℝ := 4*modeCofactorShapeConst*(q:ℝ)^2/Real.log q

/-- At the two actual dimensions q and q+1, the normalized and
unnormalized bounds have the same quantitative scale. RR is used
only at its specified integration count and to establish nonzero
determinants/constant coefficients, not to assume the cofactor bounds. -/
theorem thetaTwoInverseColumns_factorial_bound_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq₀ : 0 < q), ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
      ∀ t ∈ Ioc (0:ℝ) T,
      let A := thetaColumnAmplitude q
      let K := thetaColumnScale q
      (∀ j : Fin q, |firstInverseColumn (thetaMoment t) q j| ≤
        |firstInverseColumn (thetaMoment t) q ⟨0,hq₀⟩| * (A*K^j.val/(j.val.factorial:ℝ))) ∧
      (∀ j : Fin (q+1), |firstInverseColumn (thetaMoment t) (q+1) j| ≤
        |firstInverseColumn (thetaMoment t) (q+1) 0| * (A*K^j.val/(j.val.factorial:ℝ))) := by
  have H := thetaInverseColumn_factorial_bound_at_dimension T
  rw [eventually_atTop] at H
  obtain ⟨Q₀,H⟩ := H
  filter_upwards [eventually_ge_atTop Q₀, eventually_ge_atTop (3:ℕ)]
    with q hqQ hq₃ hq₀ r hr hRR t ht
  intro A K
  have htI : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
  have hShape : 0 ≤ modeCofactorShapeConst := le_trans zero_le_one (le_max_left ..)
  have hqR : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 < Real.log q := Real.log_pos hqR
  have hAux (s : ℕ) (hqs : q ≤ s) (hs : s ≤ q+1)
      (hRs : reverseSignRegular (psi (2*s)) r) (j : Fin s) :
      |firstInverseColumn (thetaMoment t) s j| ≤
        |firstInverseColumn (thetaMoment t) s ⟨0,by omega⟩| * (A*K^j.val/(j.val.factorial:ℝ)) := by
    obtain ⟨hDet, h₀⟩ := thetaMatrix_and_zero_ne_of_rr (by omega) hRs (by omega) ht.1
    have Hs := H s (by omega) (by omega) t htI hDet j
    have hqs' : (q:ℝ) ≤ s := by exact_mod_cast hqs
    have hs' : (s:ℝ) ≤ 2*(q:ℝ) := by
      exact_mod_cast (show s ≤ 2*q by omega)
    have hlog' := Real.log_le_log (by linarith : 0 < (q:ℝ)) hqs'
    have hAmp : (168*(Real.exp 104000)^2)*(s:ℝ) ≤ A := by
      unfold A thetaColumnAmplitude
      calc
        _ ≤ (168*(Real.exp 104000)^2)*(2*(q:ℝ)) :=
          mul_le_mul_of_nonneg_left hs' (by positivity)
        _ = _ := by ring
    have hScale : modeCofactorShapeConst*(s:ℝ)^2/Real.log s ≤ K := by
      unfold K thetaColumnScale
      calc
        _ ≤ modeCofactorShapeConst*(s:ℝ)^2/Real.log q :=
          div_le_div_of_nonneg_left (by positivity) hlog hlog'
        _ ≤ modeCofactorShapeConst*(2*(q:ℝ))^2/Real.log q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hs' 2) hShape) hlog.le
        _ = _ := by ring
    have hS0 : 0 ≤ modeCofactorShapeConst*(s:ℝ)^2/Real.log s :=
      div_nonneg (by positivity) (hlog.trans_le hlog').le
    have hbound := Hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul hAmp (pow_le_pow_left₀ hS0 hScale _) (by positivity) (by
        unfold A thetaColumnAmplitude; positivity)) (by positivity : 0 ≤ (j.val.factorial:ℝ)))
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h₀)] at hbound
    simpa only [mul_comm (A*K^j.val/(j.val.factorial:ℝ))] using hbound
  exact ⟨fun j => hAux q le_rfl (by omega) hRR j,
    fun j => hAux (q+1) (by omega) le_rfl (reverseSignRegular.psi_of_le (by omega) hRR) j⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaFirstInverseColumn_ratio_eq_signed_integrals
#print axioms Nuttall.LimitTwo.thetaInverseColumn_factorial_bound_eventually_compact

#print axioms Nuttall.LimitTwo.thetaTwoInverseColumns_factorial_bound_of_RR
