import Nuttall.DeficitIISzegoDerivativeReplacement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitII
open Complex Metric Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
noncomputable section
set_option autoImplicit false

/-- Relative Szegő correction: the common scalar cancels before taking
the derivative, so no separate upper bound for the model derivative
is required. This is the correction multiplying model columns. -/
theorem c204_literal_szego_relative_jet {a b d δ L r M₀ M₁ : ℝ}
    {χ χ' : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hd : 0 < d) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hr : 0 < r) (hM₁ : 0 ≤ M₁) (hlarge : 144 ≤ d*δ)
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hder : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hsource : ∀ y ∈ Icc (-b) b, δ ≤ ‖cartPoint (χ y) y‖ ∧
      -‖cartPoint (χ y) y‖/2 ≤ χ y)
    (hgap : b+2*r ≤ |w.im|)
    (hcenter : ‖curvedRoot a b χ w‖ ≤ M₀)
    (hroot : ∀ z ∈ sphere w r, ‖curvedRoot a b χ z‖ ≤ M₁) :
    let E := szegoExponent a b χ χ' (firstModeLog d)
    let E₀ := szegoExponent a b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
    let η := M₀*(55*(L+1)/(d*δ*r))
    let ν := M₁*(55*(L+1)/(d*δ*r^2))
    let f := fun z => exp (E z-E₀ z)
    DiffContOnCl ℂ E (ball w r) →
    DiffContOnCl ℂ E₀ (ball w r) →
    η ≤ 1 →
    (∀ z, exp (E z) = exp (E₀ z)*f z) ∧
    ‖f w-1‖ ≤ 2*η ∧ ‖deriv f w‖ ≤ (1+2*η)*ν := by
  intro E E₀ η ν f hE hE₀ hη
  have hg : b+r ≤ |w.im| := by linarith
  have hv : ‖E w-E₀ w‖ ≤ η := by
    exact (c54_szegoExponent_error hb hd hδ hL hr hlarge hcont hχ hc hder hsource hg).trans
      (mul_le_mul_of_nonneg_right hcenter (by positivity))
  have hD : ‖deriv E w-deriv E₀ w‖ ≤ ν :=
    c202_szegoExponent_derivative_error_on_shifted_disk hb hd hδ hL hr hM₁
      hlarge hcont hχ hc hder hsource hgap hroot hE hE₀
  have hv' : ‖f w-1‖ ≤ 2*η :=
    (Complex.norm_exp_sub_one_le (hv.trans hη)).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hf : ‖f w‖ ≤ 1+2*η := by
    calc
      ‖f w‖ = ‖(f w-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖f w-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 1+2*η := by rw [norm_one]; linarith
  refine ⟨?_,hv',?_⟩
  · intro z
    change exp (E z) = exp (E₀ z)*exp (E z-E₀ z)
    rw [← Complex.exp_add, show E₀ z+(E z-E₀ z)=E z by ring]
  · have hA := hE.differentiableOn.differentiableAt (ball_mem_nhds _ hr)
    have hB := hE₀.differentiableOn.differentiableAt (ball_mem_nhds _ hr)
    have ht : HasDerivAt f (f w*(deriv E w-deriv E₀ w)) w :=
      (hA.hasDerivAt.sub hB.hasDerivAt).cexp
    rw [ht.deriv,norm_mul]
    exact mul_le_mul hf hD (norm_nonneg _) ((norm_nonneg _).trans hf)

end
end Nuttall.DeficitII
