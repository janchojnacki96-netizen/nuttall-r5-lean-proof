import Nuttall.DeficitIISzegoDerivativeReplacement
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitII
open Complex Metric Set Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
noncomputable section
set_option autoImplicit false

/-- Exponentiation preserves a quantitative first jet, with the
reference exponential left in its exact normalization. -/
theorem c203_exp_jet_error {E E₀ : ℂ → ℂ} {w : ℂ} {η ν M : ℝ}
    (hE : DifferentiableAt ℂ E w) (hE₀ : DifferentiableAt ℂ E₀ w)
    (hη : η ≤ 1) (hval : ‖E w-E₀ w‖ ≤ η)
    (hder : ‖deriv E w-deriv E₀ w‖ ≤ ν) (hM : ‖deriv E w‖ ≤ M) :
    ‖exp (E w)-exp (E₀ w)‖ ≤ ‖exp (E₀ w)‖*(2*η) ∧
    ‖deriv (fun z => exp (E z)) w-deriv (fun z => exp (E₀ z)) w‖ ≤
      ‖exp (E₀ w)‖*(2*η*M+ν) := by
  have heq : exp (E w)-exp (E₀ w) = exp (E₀ w)*(exp (E w-E₀ w)-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    ring
  have hv : ‖exp (E w)-exp (E₀ w)‖ ≤ ‖exp (E₀ w)‖*(2*η) := by
    rw [heq,norm_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le (hval.trans hη)).trans
      (mul_le_mul_of_nonneg_left hval (by norm_num))) (norm_nonneg _)
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hval
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  refine ⟨hv,?_⟩
  rw [hE.hasDerivAt.cexp.deriv,hE₀.hasDerivAt.cexp.deriv]
  rw [show exp (E w)*deriv E w-exp (E₀ w)*deriv E₀ w =
      (exp (E w)-exp (E₀ w))*deriv E w+exp (E₀ w)*(deriv E w-deriv E₀ w) by ring]
  calc
    _ ≤ ‖(exp (E w)-exp (E₀ w))*deriv E w‖+
        ‖exp (E₀ w)*(deriv E w-deriv E₀ w)‖ := norm_add_le _ _
    _ ≤ (‖exp (E₀ w)‖*(2*η))*M+‖exp (E₀ w)‖*ν := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hv hM (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hder (norm_nonneg _))
    _ = _ := by ring

/-- The modeled and literal Szegő factors themselves, and not only their
logs, have synchronized value and first-derivative error on the same
shifted disk. The radius loss is displayed separately. -/
theorem c203_literal_szego_factor_jet {a b d δ L r M₀ M₁ M₂ : ℝ}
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
    DiffContOnCl ℂ E (ball w r) →
    DiffContOnCl ℂ E₀ (ball w r) →
    η ≤ 1 → ‖deriv E w‖ ≤ M₂ →
    ‖exp (E w)-exp (E₀ w)‖ ≤ ‖exp (E₀ w)‖*(2*η) ∧
    ‖deriv (fun z => exp (E z)) w-deriv (fun z => exp (E₀ z)) w‖ ≤
      ‖exp (E₀ w)‖*(2*η*M₂+ν) := by
  intro E E₀ η ν hE hE₀ hη hM₂
  have hg : b+r ≤ |w.im| := by linarith
  have hv : ‖E w-E₀ w‖ ≤ η := by
    exact (c54_szegoExponent_error hb hd hδ hL hr hlarge hcont hχ hc hder hsource hg).trans
      (mul_le_mul_of_nonneg_right hcenter (by positivity))
  have hD : ‖deriv E w-deriv E₀ w‖ ≤ ν :=
    c202_szegoExponent_derivative_error_on_shifted_disk hb hd hδ hL hr hM₁
      hlarge hcont hχ hc hder hsource hgap hroot hE hE₀
  exact c203_exp_jet_error
    (hE.differentiableOn.differentiableAt (ball_mem_nhds _ hr))
    (hE₀.differentiableOn.differentiableAt (ball_mem_nhds _ hr)) hη hv hD hM₂

end
end Nuttall.DeficitII
