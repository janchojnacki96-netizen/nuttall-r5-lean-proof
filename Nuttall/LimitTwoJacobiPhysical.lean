import Nuttall.LimitTwoJacobiContinuant
import Nuttall.LimitTwoJacobiMoments

/-! Identifying the recurrence coefficients with the actual Toda
diagonal and off-diagonal ratios for the full theta Wronskians. -/
namespace Nuttall.LimitTwo
open Matrix Polynomial Set
open scoped ContDiff

private theorem jacobiMomentHankel_eq_jet (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    jacobiMomentHankel (fun i => iteratedDeriv i f t) n=hankelJet n f t := rfl

private theorem jacobiMomentHankel_det (f : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    (jacobiMomentHankel (fun i => iteratedDeriv i f t) n).det=wronskian f n t := rfl

/-- Logarithmic derivative of each physical unsigned Hankel determinant
is exactly the last coefficient of its Cramer jet system. -/
theorem jacobiMomentSolution_last_eq_deriv_div {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t : ℝ) (h : wronskian f (n+1) t ≠ 0) :
    jacobiMomentSolution (fun i => iteratedDeriv i f t) (n+1) (Fin.last n) =
      deriv (wronskian f (n+1)) t / wronskian f (n+1) t := by
  let A := hankelJet (n+1) f t
  let v := hankelJetNext (n+1) f t
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  have H := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A v hA) (Fin.last n)
  rw [Matrix.cramer_apply] at H
  have HU : A.updateCol (Fin.last n) v =
      todaJetBlock n 0 1 (fun i => iteratedDeriv i f) t := by
    ext i j
    by_cases hj : j=Fin.last n
    · subst j
      simp [A,v,hankelJetNext,Matrix.updateCol_self,todaJetBlock]
    · rw [Matrix.updateCol_ne hj]
      simp [A,hankelJet,todaJetBlock,hj]
  have Hd : HasDerivAt (wronskian f (n+1))
      (todaJetBlock n 0 1 (fun i => iteratedDeriv i f) t).det t := by
    have Hd := todaJetBlock_hasDerivAt_lastColumn n 0 (fun i => iteratedDeriv i f) t
      (fun i => smooth_hasJetDeriv hf i t)
    have E : (fun x => (todaJetBlock n 0 0 (fun i => iteratedDeriv i f) x).det) =
        wronskian f (n+1) := by
      funext x
      unfold wronskian
      congr 1
      ext i j
      simp [todaJetBlock]
    rwa [E] at Hd
  rw [Hd.deriv,← HU]
  apply (eq_div_iff h).mpr
  change ((A⁻¹ *ᵥ v) (Fin.last n))*A.det=(A.updateCol (Fin.last n) v).det
  simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using H

/-- The first derivative of the ratio of signed positive Hankel
determinants. Constant orientations cancel in their log derivatives. -/
theorem thetaToda_beta_eq_wronskian_deriv_div {q j : ℕ} {t : ℝ}
    (hA : 0 < signedThetaHankel j (2*q) t)
    (hB : 0 < signedThetaHankel (j+1) (2*q) t) :
    deriv (fun x => Real.log (signedThetaHankel (j+1) (2*q) x /
        signedThetaHankel j (2*q) x)) t =
      deriv (wronskian (psi (2*q)) (j+1)) t / wronskian (psi (2*q)) (j+1) t -
      deriv (wronskian (psi (2*q)) j) t / wronskian (psi (2*q)) j t := by
  let f := psi (2*q)
  let A := wronskian f j
  let B := wronskian f (j+1)
  let c₀ := kernelMinorSign j
  let c₁ := kernelMinorSign (j+1)
  have h0 : 0 < c₀*A t := hA
  have h1 : 0 < c₁*B t := hB
  have hc₀ := (mul_ne_zero_iff.mp h0.ne').1
  have hc₁ := (mul_ne_zero_iff.mp h1.ne').1
  have hA₀ := (mul_ne_zero_iff.mp h0.ne').2
  have hB₀ := (mul_ne_zero_iff.mp h1.ne').2
  have DA : HasDerivAt A (deriv A t) t :=
    ((wronskian_smooth (contDiff_psi (2*q)) j).differentiable (by simp) t).hasDerivAt
  have DB : HasDerivAt B (deriv B t) t :=
    ((wronskian_smooth (contDiff_psi (2*q)) (j+1)).differentiable (by simp) t).hasDerivAt
  have H := ((DB.const_mul c₁).div (DA.const_mul c₀) h0.ne').log (div_pos h1 h0).ne'
  change deriv (fun x => Real.log ((c₁*B x)/(c₀*A x))) t = deriv B t/B t-deriv A t/A t
  calc
    _ = ((c₁*deriv B t*(c₀*A t)-c₁*B t*(c₀*deriv A t))/(c₀*A t)^2)/
        ((c₁*B t)/(c₀*A t)) := H.deriv
    _ = _ := by field_simp <;> ring

/-- The exact coefficient gamma in the unsigned Hankel recurrence is
the negative of the signed Toda lambda. -/
theorem thetaToda_gamma_eq_neg_lambda (q n : ℕ) (t : ℝ) :
    let f := psi (2*q)
    let P := fun k => signedThetaHankel k (2*q) t
    (wronskian f (n+2) t*wronskian f n t)/(wronskian f (n+1) t)^2 =
      -(P n*P (n+2)/(P (n+1))^2) := by
  intro f P
  unfold P signedThetaHankel
  simp only [mul_pow,kSign_sq,one_mul]
  have E := kSign_adjacent_mul n
  rw [show kernelMinorSign n * wronskian f n t * (kernelMinorSign (n+2)*wronskian f (n+2) t) =
    (kernelMinorSign n * kernelMinorSign (n+2))*(wronskian f (n+2) t*wronskian f n t) by ring]
  rw [E,neg_one_mul,neg_div,neg_neg]

/-- The characteristic polynomial of the genuine Jacobi matrix
is the monic Wronskian operator's symbol at each positive point
where RR gives the required leading Hankel nonvanishing. -/
theorem thetaJacobiPrefix_charpoly_eval_eq_criticalJet_of_RR {q r k : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q < r) (hk : k ≤ q)
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (thetaJacobiPrefix q k t).charpoly.eval z =
      z^k-∑ i : Fin k,
        (((hankelJet k (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext k (psi (2*q)) t) i:ℂ)*z^i.val := by
  let f := psi (2*q)
  let u (i : ℕ) := iteratedDeriv i f t
  let W := fun k => wronskian f k t
  let P := fun k => signedThetaHankel k (2*q) t
  let β (k : ℕ) := deriv (fun x => Real.log
      (signedThetaHankel (k+1) (2*q) x / signedThetaHankel k (2*q) x)) t
  let Lambda (k : ℕ) := P (k-1)*P (k+1)/(P k)^2
  let a := fun k => Real.sqrt (Lambda k)
  let ev := Polynomial.eval₂RingHom Complex.ofRealHom z
  let Poly := jacobiMomentMonic u
  let J (k : ℕ) := imaginaryJacobi (q := k) β a
  change (J k).charpoly.eval z = _
  have hP (k : ℕ) (hk : k≤q) : 0 < P k :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht
  have hW (k : ℕ) (hk : k≤q) : W k ≠ 0 :=
    (mul_ne_zero_iff.mp (hP k hk).ne').2
  have hU (k : ℕ) (hk : k≤q) : (jacobiMomentHankel u k).det ≠ 0 := hW k hk
  have hβ₀ (hq : 1≤q) : β 0=jacobiMomentSolution u 1 0 := by
    change deriv (fun x => Real.log (signedThetaHankel 1 (2*q) x / signedThetaHankel 0 (2*q) x)) t=_
    rw [thetaToda_beta_eq_wronskian_deriv_div (hP 0 (by omega)) (hP 1 hq)]
    have h0 : wronskian f 0=fun _ => 1 := by funext x; simp [wronskian]
    change deriv (wronskian f 1) t / wronskian f 1 t -
      deriv (wronskian f 0) t / wronskian f 0 t = _
    rw [h0,deriv_const,zero_div,sub_zero]
    exact (jacobiMomentSolution_last_eq_deriv_div (contDiff_psi _) 0 t (hW 1 hq)).symm
  have hβ (n : ℕ) (hn : n+2≤q) : β (n+1)=(Poly (n+1)).coeff n-(Poly (n+2)).coeff (n+1) := by
    have H1 := jacobiMomentSolution_last_eq_deriv_div (contDiff_psi (2*q)) n t (hW (n+1) (by omega))
    have H2 := jacobiMomentSolution_last_eq_deriv_div (contDiff_psi (2*q)) (n+1) t (hW (n+2) hn)
    change deriv (fun x => Real.log (signedThetaHankel (n+1+1) (2*q) x /
      signedThetaHankel (n+1) (2*q) x)) t=_
    rw [thetaToda_beta_eq_wronskian_deriv_div (hP (n+1) (by omega)) (hP (n+2) hn)]
    change _= (jacobiMomentMonic u (n+1)).coeff n-(jacobiMomentMonic u (n+1+1)).coeff (n+1)
    rw [jacobiMomentMonic_coeff_succ_last,jacobiMomentMonic_coeff_succ_last,H1,H2]
    ring
  have hA (n : ℕ) (hn : n+2≤q) :
      (a (n+1))^2 =
        -((jacobiMomentHankel u (n+2)).det*(jacobiMomentHankel u n).det/
          (jacobiMomentHankel u (n+1)).det^2) := by
    have hLambda : 0 ≤ Lambda (n+1) := div_nonneg (mul_nonneg
      (hP ((n+1)-1) (by omega)).le (hP (n+2) hn).le) (sq_nonneg _)
    unfold a
    rw [Real.sq_sqrt hLambda]
    change _ = -(W (n+2)*W n/(W (n+1))^2)
    have H := thetaToda_gamma_eq_neg_lambda q n t
    change W (n+2)*W n/(W (n+1))^2=-(P n*P (n+2)/(P (n+1))^2) at H
    rw [H,neg_neg]
    simp [Lambda]
  have H : ∀ n ≤ q, (J n).charpoly.eval z=ev (Poly n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero =>
        unfold J Poly
        rw [imaginaryJacobi_charpoly_eval_zero,jacobiMomentMonic_zero,map_one]
      | succ n =>
        cases n with
        | zero =>
          unfold J Poly
          rw [imaginaryJacobi_charpoly_eval_one,jacobiMomentMonic_one,hβ₀ hn,map_sub]
          simp [ev,Complex.ofRealHom]
        | succ n =>
          have hB := hβ n hn
          have hG := hA n hn
          have hR := jacobiMomentMonic_recurrence u n (hU n (by omega))
            (hU (n+1) (by omega)) (hU (n+2) hn)
          change (imaginaryJacobi (q := n+2) β a).charpoly.eval z=ev (jacobiMomentMonic u (n+2))
          rw [imaginaryJacobi_charpoly_eval_succ_succ]
          change (z-(β (n+1):ℂ))*(J (n+1)).charpoly.eval z+
            (a (n+1):ℂ)^2*(J n).charpoly.eval z=_
          rw [ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]
          change _=ev (Poly (n+2))
          rw [show Poly (n+2)=(Polynomial.X-Polynomial.C (β (n+1)))*Poly (n+1)-
              Polynomial.C ((jacobiMomentHankel u (n+2)).det*(jacobiMomentHankel u n).det/
                (jacobiMomentHankel u (n+1)).det^2)*Poly n from by rw [hB]; exact hR]
          rw [show (a (n+1):ℂ)^2=((-((jacobiMomentHankel u (n+2)).det*(jacobiMomentHankel u n).det/
                (jacobiMomentHankel u (n+1)).det^2):ℝ):ℂ) by exact_mod_cast hG]
          simp only [map_sub,map_mul,ev,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C,
            Complex.ofRealHom_eq_coe,Complex.ofReal_neg]
          ring
  rw [H k hk]
  unfold ev Poly jacobiMomentMonic
  rw [map_sub,map_sum]
  simp only [map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X_pow,Polynomial.eval₂_C,
    Complex.ofRealHom_eq_coe] <;> rfl

/-- The characteristic polynomial of the genuine Jacobi matrix
is the monic Wronskian operator's symbol at each positive point
where RR gives the required leading Hankel nonvanishing. -/
theorem thetaJacobi_charpoly_eval_eq_criticalJet_of_RR {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q < r)
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (thetaJacobi q t).charpoly.eval z =
      z^q-∑ i : Fin q,
        (((hankelJet q (psi (2*q)) t)⁻¹ *ᵥ hankelJetNext q (psi (2*q)) t) i:ℂ)*z^i.val := by
  exact thetaJacobiPrefix_charpoly_eval_eq_criticalJet_of_RR hRR hr le_rfl ht z

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.jacobiMomentSolution_last_eq_deriv_div
#print axioms Nuttall.LimitTwo.thetaToda_beta_eq_wronskian_deriv_div
#print axioms Nuttall.LimitTwo.thetaToda_gamma_eq_neg_lambda

#print axioms Nuttall.LimitTwo.thetaJacobi_charpoly_eval_eq_criticalJet_of_RR
