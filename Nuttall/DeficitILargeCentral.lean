import Nuttall.DeficitILargeMass
import Nuttall.LimitTwoGammaVandermondeIntegral
import Nuttall.LimitTwoGammaPositivePart
import Nuttall.ShiftCentralSlicePolynomial
import Nuttall.ShiftedWronskian
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Nuttall.DeficitI

open MeasureTheory Set
open scoped BigOperators

/-- Only the first theta mode is active below 17/50. -/
private theorem first_mode_17_50
    (j : ℕ) {u : ℝ}
    (hu : 0 < u) (huB : u < 17/50) :
    shiftedMoment j u = tailMomentWeight j u := by
  have hlog : (17/25:ℝ) < Real.log 2 := by
    linarith only [Real.log_two_gt_d9]

  have hactive : activeThetaIndices u = {1} := by
    ext n
    rw [mem_activeThetaIndices, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hnu⟩
      by_contra hne
      have hn₂ : (2:ℝ) ≤ n := by
        exact_mod_cast (show 2 ≤ n by omega)
      have hln := Real.log_le_log (by norm_num) hn₂
      unfold thetaKnot at hnu
      linarith only [hnu,hln,hlog,huB]
    · rintro rfl
      simpa [thetaKnot] using hu

  rw [shiftedMoment_eq_sum_active, hactive]
  simp [thetaKnot]

/-- Strict central evaluation for the actual
shifted moments, including ranks above q. -/
theorem large_central_eval_pos_17_50
    {q p : ℕ}
    (hq : 12 ≤ q)
    (hrank : 3*p ≤ 4*q)
    (u : Fin p → ℝ)
    (hu : StrictMono u)
    (huB : ∀ i, u i ∈ Ioo 0 (17/50:ℝ)) :
    0 < (Matrix.of (fun i j : Fin p =>
      shiftedMoment (2*q-p+j.val-1) (u i))).det := by
  classical

  let N : ℕ := 2*q-p-1

  have hN : N+p+1 = 2*q := by
    dsimp [N]
    omega

  have hidx (j : Fin p) :
      2*q-p+j.val-1 = N+j.val := by
    dsimp [N]
    omega

  have hqR : (12:ℝ) ≤ q := by
    exact_mod_cast hq

  have he2 : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,
      Real.exp_add]
    nlinarith only [
      mul_nonneg
        (sub_nonneg.mpr Real.exp_one_lt_three.le)
        (show 0 ≤ 3+Real.exp 1 by positivity)]

  have heinv : (1/9:ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le
      (Real.exp_pos _) he2

  have hcut :
      (17/50:ℝ) ≤
        ((N+p+1:ℕ):ℝ)/4 * Real.exp (-2) := by
    rw [hN]
    push_cast
    calc
      _ ≤ (2*(q:ℝ)/4)*(1/9) := by linarith
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left heinv
          (by positivity)

  -- Existing strict positivity of the full Gamma moment.
  have hI :=
    (LimitTwo.fullGammaInverseMoment_ratio u
      (B := (17/50:ℝ))
      (by norm_num)
      (fun i => (huB i).1.le)
      (fun i => (huB i).2.le)
      N hcut).2.1

  have hI' :
      0 < ∫ y in Ioi (0:ℝ),
        (∏ i : Fin p, (y-u i)) *
          (y^N * Real.exp (-y)) := by
    unfold LimitTwo.polyGammaIntegral at hI
    simpa only [LimitTwo.nodePolynomial_eval,
      mul_assoc, mul_left_comm] using hI

  have hV : 0 < (Matrix.vandermonde u).det := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_pos fun i _ =>
      Finset.prod_pos fun j hj =>
        sub_pos.mpr (hu (Finset.mem_Ioi.mp hj))

  have hC :
      0 < (LimitTwo.correctedVandermonde u N).det := by
    apply (mul_pos_iff_of_pos_left
      (show 0 < ((N+p).factorial:ℝ)
        by positivity)).mp
    rw [LimitTwo.correctedVandermonde_det_gamma_factor]
    exact mul_pos hV hI'

  -- Exact positive row and column factors.
  have hmat :
      Matrix.of (fun i j : Fin p =>
        shiftedMoment (2*q-p+j.val-1) (u i)) =
      Matrix.diagonal (fun i => (u i)^N) *
        LimitTwo.correctedVandermonde u N *
        Matrix.diagonal
          (fun j : Fin p =>
            1/((N+j.val).factorial:ℝ)) := by
    ext i j
    simp only [Matrix.of_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [first_mode_17_50 _ (huB i).1 (huB i).2,
      hidx j]
    unfold tailMomentWeight LimitTwo.correctedVandermonde
    rw [pow_succ (u i) (N+j.val),
      Nat.factorial_succ (N+j.val),
      pow_add (u i) N j.val]
    push_cast
    field_simp <;> ring

  rw [hmat]
  simp only [Matrix.det_mul, Matrix.det_diagonal]
  exact mul_pos
    (mul_pos
      (Finset.prod_pos fun i _ =>
        pow_pos (huB i).1 _)
      hC)
    (Finset.prod_pos fun j _ => by positivity)

/-- Discharge hmass for the actual physical
orthant integrand. -/
theorem large_actual_abs_mass_pos
    {q p : ℕ} {X : ℝ}
    (hq : 12 ≤ q)
    (hrank : 3*p ≤ 4*q)
    (hX : 0 < X) :
    0 < ∫ u,
      |shiftedOrthantIntegrand X
        (fun i _ : Fin p =>
          shiftedMoment (2*q-p+i.val-1)) u|
        ∂positiveOrthant p :=
  large_abs_mass_pos_of_eval hX
    (fun i : Fin p => 2*q-p+i.val-1)
    (large_central_eval_pos_17_50 hq hrank)

/-- Transfer the extended separated-moment identity
to the exact physical orthant representation.

The only analytic input is hsep, which must be
supplied by the recovered D1 module.
-/
theorem orthant_rep_of_separated
    {p m : ℕ}
    (hp : 1 ≤ p)
    (hm : p-1+2 ≤ m)
    (t : ℝ) (ht : 0 ≤ t)
    (hsep :
      (2:ℝ)^p *
        ((-1:ℝ)^(p*(p-1)/2) *
          wronskian (psi m) p t) =
      (Matrix.of (fun i j : Fin p =>
        ∫ s in Ici t,
          tailMomentWeight (m-(p-1)+i.val-2) (s-t) *
            auxiliarySignedJet j.val s)).det) :
    (-1:ℝ)^(p*(p-1)/2) *
      wronskian (psi m) p t =
    ((thetaScale t * Real.exp t / 2)^p *
      (4*thetaScale t)^(p*(p-1)/2) /
      p.factorial) *
      ∫ u, shiftedOrthantIntegrand (thetaScale t)
        (fun i _ : Fin p =>
          shiftedMoment (m-p+i.val-1)) u
        ∂positiveOrthant p := by

  have hk (i : Fin p) :
      m-(p-1)+i.val-2 = m-p+i.val-1 := by
    omega

  have h := Literature.andreief
    (volume.restrict (Ici t))
    (fun i : Fin p => fun s =>
      tailMomentWeight (m-(p-1)+i.val-2) (s-t))
    (fun j : Fin p => auxiliarySignedJet j.val)
    (fun i j =>
      weight_mul_signedJet_integrable
        (m-(p-1)+i.val-2) j.val ht)

  rw [← hsep, andreief_integral_eq_shifted _ ht] at h
  simp only [hk] at h

  have hfac : (p.factorial:ℝ) ≠ 0 := by
    positivity

  have hpow : (2:ℝ)^p ≠ 0 :=
    pow_ne_zero _ (by norm_num)

  rw [div_pow]
  field_simp
  linear_combination h

#print axioms large_central_eval_pos_17_50
#print axioms large_actual_abs_mass_pos
#print axioms orthant_rep_of_separated

end Nuttall.DeficitI
