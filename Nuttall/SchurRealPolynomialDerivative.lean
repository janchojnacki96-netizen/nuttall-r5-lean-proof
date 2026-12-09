import Nuttall.PolynomialCosineSecondDerivative
import Mathlib.Analysis.Complex.RealDeriv

namespace Nuttall

open Polynomial
open scoped Polynomial ContDiff

private theorem schurIteratedDeriv_re_on_real {f : ℂ → ℂ} (hf : ContDiff ℂ ∞ f)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ => (f (x:ℂ)).re) t =
      (iteratedDeriv k f (t:ℂ)).re := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : Differentiable ℂ (iteratedDeriv k f) :=
      (contDiff_iff_iteratedDeriv.mp hf).2 k (by simp)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hd (t:ℂ)).hasDerivAt.comp_ofReal)).deriv

/-- The complex Cauchy estimate controls the actual real interpolation
curve, with no change in its constant or polynomial degree. -/
theorem abs_iteratedDeriv_two_eval_real_cos_le {P : ℝ[X]} {n : ℕ}
    (hn : 0 < n) (hP : P.natDegree ≤ n) {a b B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ t : ℝ, |t| ≤ 1 → |P.eval (a+b*t)| ≤ B) (θ : ℝ) :
    |iteratedDeriv 2 (fun t : ℝ => P.eval (a+b*Real.cos t)) θ| ≤ 4*(n:ℝ)^2*B := by
  let Q : ℂ[X] := P.map Complex.ofRealHom
  let f (z : ℂ) := Q.eval ((a:ℂ)+(b:ℂ)*Complex.cos z)
  have he (t : ℝ) : Q.eval ((a:ℂ)+(b:ℂ)*(t:ℂ)) = Complex.ofReal (P.eval (a+b*t)) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_add]
    change Q.eval (Complex.ofRealHom (a+b*t)) = Complex.ofRealHom (P.eval (a+b*t))
    dsimp only [Q]
    rw [Polynomial.eval_map,Polynomial.eval₂_hom]
  have hQ : Q.natDegree ≤ n := natDegree_map_le.trans hP
  have hd : Differentiable ℂ f := by
    unfold f
    exact Q.differentiable.comp ((Complex.differentiable_cos.const_mul (b:ℂ)).const_add (a:ℂ))
  have hc : ContDiff ℂ ∞ f := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hd).contDiff
  have hf : (fun t : ℝ => (f (t:ℂ)).re) = fun t : ℝ => P.eval (a+b*Real.cos t) := by
    funext t
    dsimp only [f]
    rw [← Complex.ofReal_cos,he,Complex.ofReal_re]
  have hs : ∀ t : ℝ, |t| ≤ 1 → ‖Q.eval ((a:ℂ)+(b:ℂ)*(t:ℂ))‖ ≤ B := by
    intro t ht
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact hB t ht
  rw [← hf,schurIteratedDeriv_re_on_real hc]
  exact (Complex.abs_re_le_norm _).trans
    (norm_iteratedDeriv_two_eval_complex_cos_le hn hQ hB₀ hs θ)

#print axioms abs_iteratedDeriv_two_eval_real_cos_le

end Nuttall
