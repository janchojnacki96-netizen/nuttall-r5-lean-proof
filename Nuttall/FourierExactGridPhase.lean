import Nuttall.FourierExactPhase
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Nuttall

open Complex

noncomputable def witnessDFTRoot (N : ℕ) : ℂ :=
  Complex.exp (2*(Real.pi:ℂ)*I/(N:ℂ))

theorem witnessDFTRoot_primitive (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot (witnessDFTRoot N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- At the sample x=Tj/N the positive series phase is exactly
the j-th power of the k-th power of the primitive N-th root. -/
theorem witnessFourierPhase_at_exact_grid {T : ℝ} (hT : T ≠ 0) {N : ℕ} (hN : N ≠ 0)
    (k : ℤ) (j : ℕ) :
    fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) ((T*(j:ℝ)/(N:ℝ):ℝ):ℂ) =
      (witnessDFTRoot N ^ k)^j := by
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT
  have hNc : (N:ℂ) ≠ 0 := by exact_mod_cast hN
  unfold witnessDFTRoot fourierWitnessPhase
  rw [← Complex.exp_int_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp <;> ring

#print axioms witnessFourierPhase_at_exact_grid

end Nuttall
