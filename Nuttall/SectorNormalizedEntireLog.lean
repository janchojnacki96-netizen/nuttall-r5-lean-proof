import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue

namespace Nuttall

open Complex Set

/-- Entire zero-free functions have a global analytic logarithm after
division by their nonzero value at the origin. -/
theorem exists_normalized_entire_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ z, f z≠0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0=0 ∧
      ∀ z, Complex.exp (g z)=f z/f 0 := by
  let d : ℂ → ℂ := fun z => deriv f z/f z
  have hd : Differentiable ℂ d := hf.deriv.div hf hn
  obtain ⟨g,hg₀,hg⟩ := hd.isExactOn_univ.with_val_at 0 0
  have hg' (z : ℂ) := hg z (mem_univ z)
  have hgD : Differentiable ℂ g := fun z => (hg' z).differentiableAt
  let Q : ℂ → ℂ := fun z => f z * Complex.exp (-(g z))
  have hQ (z : ℂ) : HasDerivAt Q 0 z := by
    have H : HasDerivAt Q (deriv f z * Complex.exp (-(g z)) +
        f z * (Complex.exp (-(g z)) * (-(deriv f z/f z)))) z :=
      (hf z).hasDerivAt.mul ((Complex.hasDerivAt_exp (-(g z))).comp z (hg' z).neg)
    have hzero : deriv f z * Complex.exp (-(g z)) +
        f z * (Complex.exp (-(g z)) * (-(deriv f z/f z))) = 0 := by
      field_simp [hn z] <;> ring
    rwa [hzero] at H
  have hQC (z : ℂ) : Q z = f 0 := by
    simpa [Q,hg₀] using is_const_of_deriv_eq_zero
      (fun z => (hQ z).differentiableAt) (fun z => (hQ z).deriv) z 0
  refine ⟨g,hgD,hg₀,?_⟩
  intro z
  apply (eq_div_iff (hn 0)).2
  calc
    Complex.exp (g z) * f 0 = Complex.exp (g z) * Q z := by rw [hQC]
    _ = f z * (Complex.exp (g z)*Complex.exp (-(g z))) := by dsimp [Q]; ring
    _ = f z := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

#print axioms exists_normalized_entire_log

end Nuttall
