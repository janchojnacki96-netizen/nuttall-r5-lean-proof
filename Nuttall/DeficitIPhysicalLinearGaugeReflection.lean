import Nuttall.DeficitIPhysicalUpperVerticalGSum
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex
open scoped ComplexConjugate
noncomputable section

theorem physicalVerticalGConstant_height_period (a u h R lam eps : ℝ) :
    upperVerticalGConstant a u h R lam eps =
      conj (upperVerticalGConstant a u h R lam eps) +
        (2*(Real.pi:ℂ)*I)*(lam:ℂ) := by
  unfold upperVerticalGConstant
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat] <;>
    push_cast <;> ring

/-- With the literal upper normalization held fixed at both endpoints,
the *linear* gauge exponentials both acquire the same parity factor.
If the lower normalization is conjugated instead, they acquire none.
The quadratic multiplier must not be used to infer linear equality. -/
theorem physicalVerticalG_linear_gauge_reflection
    (a u h R lam eps q : ℝ) (p : ℤ) (hq : q*lam = (p:ℝ)) (G : ℂ) :
    let ell := upperVerticalGConstant a u h R lam eps
    let A := (q:ℂ)*(G-ell/2)
    let B := (q:ℂ)*(conj G-ell/2)
    let k := (-1:ℂ)^p
    Complex.exp B = k * conj (Complex.exp A) ∧
      Complex.exp (-B) = k * conj (Complex.exp (-A)) := by
  intro ell A B k
  have hqC : (q:ℂ)*(lam:ℂ) = (p:ℂ) := by exact_mod_cast hq
  have hEll : ell = conj ell+(2*(Real.pi:ℂ)*I)*(lam:ℂ) :=
    physicalVerticalGConstant_height_period a u h R lam eps
  have hBA : B = conj A-(p:ℂ)*((Real.pi:ℂ)*I) := by
    have H : B = conj A-((q:ℂ)*(lam:ℂ))*((Real.pi:ℂ)*I) := by
      dsimp only [A,B]
      simp only [map_mul, map_sub, map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
      have He : (q:ℂ)*(conj G-ell/2) -
          (q:ℂ)*(conj G-conj ell/2) =
          -((q:ℂ)*(lam:ℂ))*((Real.pi:ℂ)*I) := by
        calc
          _ = -((q:ℂ)/2)*(ell-conj ell) := by ring
          _ = _ := by
            have Hd : ell-conj ell = (2*(Real.pi:ℂ)*I)*(lam:ℂ) := by
              linear_combination hEll
            rw [Hd]
            ring
      linear_combination He
    simpa only [hqC] using H
  have hP : Complex.exp ((p:ℂ)*((Real.pi:ℂ)*I)) = k := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hM : Complex.exp (-((p:ℂ)*((Real.pi:ℂ)*I))) = k := by
    rw [show -((p:ℂ)*((Real.pi:ℂ)*I)) = (p:ℂ)*(-((Real.pi:ℂ)*I)) by ring,
      Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]
  constructor
  · rw [hBA, sub_eq_add_neg, Complex.exp_add, hM, Complex.exp_conj, mul_comm]
  · rw [hBA, neg_sub, sub_eq_add_neg, Complex.exp_add, hP, ← map_neg, Complex.exp_conj]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalVerticalGConstant_height_period
#print axioms Nuttall.DeficitI.physicalVerticalG_linear_gauge_reflection
