import Nuttall.SchurRealPolynomialDerivative
import Nuttall.SchurAngularFeedback
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Nuttall

open Polynomial Set
open scoped Polynomial ContDiff

/-- Certified bounds at the angular samples give a lower bound everywhere
on the polynomial interval; the error depends on the sampled range. -/
theorem schurPolynomial_lower_of_double_lattice {P : ℝ[X]} {n q N : ℕ}
    (hn : 0 < n) (hP : P.natDegree ≤ n) (hq : 2 ≤ q) (hN : 0 < N)
    (hNn : 2*q*n ≤ N) {a b L U : ℝ}
    (hNodes : ∀ j ≤ N, L ≤ P.eval (a+b*Real.cos (schurAngle N j)) ∧
                               P.eval (a+b*Real.cos (schurAngle N j)) ≤ U)
    {t : ℝ} (ht : |t| ≤ 1) :
    L-5*(U-L)/(8*(q:ℝ)^2-10) ≤ P.eval (a+b*t) := by
  let f (z : ℝ) := P.eval (a+b*Real.cos z)
  have hc : ContDiff ℝ ∞ f := by
    have hP' : ContDiff ℝ ∞ (fun z : ℝ => P.eval z) := by
      simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
        (P.contDiff_aeval (n:=∞) : ContDiff ℝ ∞ (fun z : ℝ => aeval z P))
    have hcos : ContDiff ℝ ∞ Real.cos := Real.contDiff_cos
    exact hP'.comp (contDiff_const.add (contDiff_const.mul hcos))
  have hd : Differentiable ℝ f := hc.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.mp hc).2).differentiable (by simp)
  have hD (x y : ℝ) (hx : IsMinOn f (Icc 0 Real.pi) x)
      (hy : IsMaxOn f (Icc 0 Real.pi) y) (z : ℝ) :
      |deriv (deriv f) z| ≤ 2*(n:ℝ)^2*(f y-f x) := by
    let m : ℝ := (f x+f y)/2
    let Q : ℝ[X] := P-C m
    have hQ : Q.natDegree ≤ n := by
      simpa only [max_self] using (natDegree_sub_le_of_le hP (show (C m).natDegree ≤ n by simp))
    have hBound (u : ℝ) (hu : |u| ≤ 1) :
        |Q.eval (a+b*u)| ≤ (f y-f x)/2 := by
      have hcos := Real.cos_arccos (abs_le.mp hu).1 (abs_le.mp hu).2
      have hmem : Real.arccos u ∈ Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩
      have hl := hx hmem
      have hh := hy hmem
      change f x ≤ P.eval (a+b*Real.cos (Real.arccos u)) at hl
      change P.eval (a+b*Real.cos (Real.arccos u)) ≤ f y at hh
      rw [hcos] at hl hh
      rw [show Q.eval (a+b*u) = P.eval (a+b*u)-m by simp [Q], abs_le]
      dsimp only [m]
      constructor <;> linarith
    have hB := le_trans (abs_nonneg _) (hBound 0 (by norm_num))
    have hC := abs_iteratedDeriv_two_eval_real_cos_le hn hQ hB hBound z
    have he : (fun r : ℝ => Q.eval (a+b*Real.cos r)) = fun r => -m+f r := by
      funext r
      simp only [Q, eval_sub, eval_C, f]
      ring
    rw [he, iteratedDeriv_const_add (by norm_num : 0 < 2) (-m)] at hC
    simp only [show iteratedDeriv 2 f = deriv (deriv f) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at hC
    exact hC.trans (by ring_nf; rfl)
  have ht' := abs_le.mp ht
  simpa only [f, Real.cos_arccos ht'.1 ht'.2] using
    schurAngular_lower_of_double_lattice hq hN hNn hc.continuous
      (fun z => (hd z).hasDerivAt) (fun z => (hdd z).hasDerivAt) hD hNodes
      (θ:=Real.arccos t) ⟨Real.arccos_nonneg t,Real.arccos_le_pi t⟩

#print axioms schurPolynomial_lower_of_double_lattice

end Nuttall
