import Nuttall.LimitTwoThetaScalarBound
import Nuttall.LimitTwoFarModeScales
import Nuttall.LimitTwoCriticalCorrection

/-! Actual §10.4 for the full theta. The physical coefficients from
§7.1 are inserted in the signed and absolute distant-mode sums. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology BigOperators

/-- The coefficient of the derivative of order a-l in (7.1), for
0≤l≤a. For l>0 its sign is (-1)^(l+1): the factor (-1)^a
in (7.1) multiplies (-D)^(a-l) and the preceding minus sign.
It is zero outside the differential symbol's support. -/
noncomputable def thetaDifferentialCoefficient (q : ℕ) (t : ℝ) (l : ℕ) : ℝ :=
  if hl : l = 0 then 1 else
    if hq : l ≤ q then (-1 : ℝ)^(l+1) * borderVector (thetaMoment t) q ⟨l-1,by omega⟩
    else 0

@[simp] theorem thetaDifferentialCoefficient_zero (q : ℕ) (t : ℝ) :
    thetaDifferentialCoefficient q t 0 = 1 := by simp [thetaDifferentialCoefficient]

/-- The positive-index part of (7.1) is exactly the signed physical
coefficient above before summing modes; the same identity holds with
any individual mode in place of the full theta. -/
theorem thetaDifferentialCoefficient_apply_of_pos {q a l : ℕ} {t : ℝ}
    (hl : 0 < l) (hlq : l ≤ q) (hla : l ≤ a) (D : ℝ) :
    thetaDifferentialCoefficient q t l * D =
      -((-1 : ℝ)^a * borderVector (thetaMoment t) q ⟨l-1,by omega⟩ *
        (((-1 : ℝ)^(a-l))*D)) := by
  unfold thetaDifferentialCoefficient
  rw [dite_eq_right hl.ne', dite_eq_left hlq]
  have hParity : ((-1 : ℝ)^(a-l))*((-1 : ℝ)^(a-l)) = 1 := by
    rw [← mul_pow]
    norm_num
  have hSplit : (-1 : ℝ)^a = (-1 : ℝ)^l * (-1 : ℝ)^(a-l) := by
    rw [← pow_add, Nat.add_sub_of_le hla]
  rw [hSplit,pow_succ]
  calc
    _ = -(((-1 : ℝ)^l * borderVector (thetaMoment t) q ⟨l-1,by omega⟩)*D) := by ring
    _ = _ := by
      conv_rhs =>
        rw [show -( (-1 : ℝ)^l * (-1 : ℝ)^(a-l) *
              borderVector (thetaMoment t) q ⟨l-1,by omega⟩ * ((-1 : ℝ)^(a-l) * D)) =
            -(((-1 : ℝ)^(a-l))*((-1 : ℝ)^(a-l)) *
              (((-1 : ℝ)^l * borderVector (thetaMoment t) q ⟨l-1,by omega⟩)*D)) by ring, hParity, one_mul]

/-- The differential and integral parts of the actual critical family
are split at the exact index l=a, with no differentiation of the
coefficients. This identifies the coefficient used in the mode sums
with the one in the Wronskian-based operator. -/
theorem criticalFamily_eq_actual_differential_and_integrated {q a r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q < r) {t : ℝ} (ht : 0 < t) :
    criticalFamily (2*q) q a t = iteratedDeriv a (psi 0) t +
      ∑ j : Fin q, if j.val+1 ≤ a then
        thetaDifferentialCoefficient q t (j.val+1) * iteratedDeriv (a-(j.val+1)) (psi 0) t
      else -(borderVector (thetaMoment t) q j * iteratedDeriv a (psi (j.val+1)) t) := by
  rw [criticalFamily_eq_border_correction_of_reverseSignRegular hRR hr a ht,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let l := j.val+1
  have hq : l ≤ q := by dsimp [l]; omega
  by_cases hla : l ≤ a
  · change -(borderVector (thetaMoment t) q j * iteratedDeriv a (psi l) t) =
      (if l ≤ a then thetaDifferentialCoefficient q t l * iteratedDeriv (a-l) (psi 0) t
      else -(borderVector (thetaMoment t) q j * iteratedDeriv a (psi l) t))
    simp only [ite_eq_left hla]
    have H : iteratedDeriv a (psi l) t = (-1 : ℝ)^l * iteratedDeriv (a-l) (psi 0) t := by
      rw [show a=(a-l)+l by omega]
      simp only [Nat.add_sub_cancel]
      have hh : iteratedDeriv ((a-l)+l) (psi l) =
          iteratedDeriv (a-l) (iteratedDeriv l (psi l)) := by
        simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
      rw [hh, show iteratedDeriv l (psi l) = fun x => (-1 : ℝ)^l * psi 0 x by
        funext x
        simpa only [Nat.sub_self] using iteratedDeriv_psi (m := l) (k := l) le_rfl x]
      exact iteratedDeriv_const_mul_field _ _
    rw [H]
    unfold thetaDifferentialCoefficient
    rw [dite_eq_right (show l ≠ 0 by dsimp [l]; omega), dite_eq_left hq]
    have J : (⟨l-1,by omega⟩ : Fin q) = j := by apply Fin.ext; simp [l]
    rw [J,pow_succ]
    ring
  · exact (ite_eq_right hla).symm

theorem thetaDifferentialCoefficient_factorial_bound_of_border {q : ℕ} {t E K : ℝ}
    (hE : 1 ≤ E) (hK : 0 ≤ K)
    (hB : ∀ i : Fin q, |borderVector (thetaMoment t) q i| ≤
      E*K^(i.val+1)/((i.val+1).factorial:ℝ)) (l : ℕ) :
    |thetaDifferentialCoefficient q t l| ≤ E*K^l/(l.factorial:ℝ) := by
  by_cases hl : l = 0
  · subst l
    simpa using hE
  unfold thetaDifferentialCoefficient
  rw [dite_eq_right hl]
  split
  next hq =>
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa only [Nat.sub_add_cancel (show 1 ≤ l by omega)] using
      hB ⟨l-1,by omega⟩
  next _ =>
    simp only [abs_zero]
    positivity

/-- Actual (10.4) on a fixed compact interval with positive lower
endpoint. The same RR at level 2q and ranks r>q+1 as in (7.4)
suffices. Distant modes keep their original order-a mask, not a new
mask depending on l. This does not estimate the near modes. -/
theorem exists_eventually_actual_far_theta_weighted_sum_le_exp_decay
    {t₀ T δ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ T) (hδ : 0 < δ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ q : ℕ in atTop,
      let a := criticalWindowRadius q
      let B := farModeCutoff q
      ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Icc t₀ T, ∀ S : Finset ℕ, (∀ l ∈ S, l ≤ B) →
        (∀ l ∈ S, Summable (farThetaDerivativeAbs a (a-l) t δ)) ∧
        (let U := C * ((a : ℝ) * Real.sqrt a) * (a.factorial : ℝ) *
            (Real.pi/8)⁻¹^a * Real.exp (-η*a)
         (∑ l ∈ S, |thetaDifferentialCoefficient q t l| *
           (∑' j, farThetaDerivativeAbs a (a-l) t δ j)) ≤ U ∧
         |∑ l ∈ S, thetaDifferentialCoefficient q t l *
            (∑' j, farThetaDerivativeSigned a (a-l) t δ j)| ≤ U) := by
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C,η,hC,hη,H⟩ := exists_eventually_far_theta_weighted_sum_le_exp_decay
    (e := 3) (k := 8*modeCofactorShapeConst) ht hδ (by norm_num) (by positivity)
  refine ⟨C,η,hC,hη,?_⟩
  filter_upwards [H,thetaBorderVector_7_4_eventually_compact_of_RR T,
    eventually_ge_atTop (4:ℕ)] with q hFar h7 hq
  intro a B r hr hRR t ht' S hS
  let E := thetaBorderAmplitude q
  let K := 2*thetaColumnScale q
  have hE : 1 ≤ E := h7.1
  have htI : t ∈ Ioc (0:ℝ) T := ⟨ht₀.trans_le ht'.1,ht'.2⟩
  have hLog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hK : 0 ≤ K := by unfold K thetaColumnScale; positivity
  have hEmax : E ≤ (q:ℝ)^(3:ℝ) := by
    simpa only [show (3:ℝ)=(3:ℕ) from rfl, Real.rpow_natCast] using h7.2.1
  have hScale : K ≤ 8*modeCofactorShapeConst*(q:ℝ)^2/Real.log q := by
    unfold K thetaColumnScale
    apply le_of_eq
    ring
  exact hFar ht'.1 ht'.2 (zero_le_one.trans hE) hK hEmax hScale S _
    hS (fun l _ => thetaDifferentialCoefficient_factorial_bound_of_border
      hE hK (h7.2.2 r hr hRR t htI) l)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.criticalFamily_eq_actual_differential_and_integrated
#print axioms Nuttall.LimitTwo.exists_eventually_actual_far_theta_weighted_sum_le_exp_decay
