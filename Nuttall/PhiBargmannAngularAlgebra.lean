import Nuttall.PhiBargmannAngularBessel

namespace Nuttall

open scoped ENNReal
noncomputable section

variable {T : ℝ} [Fact (0 < T)]

theorem bargmannAngularMode_zero :
    bargmannAngularMode (0 : ℤ × ℤ) = (1 : C(AddCircle T × AddCircle T, ℂ)) := by
  ext z
  simp [bargmannAngularMode, fourier_zero]

theorem bargmannAngularMode_add (i j : ℤ × ℤ) :
    bargmannAngularMode (T:=T) (i+j) =
      bargmannAngularMode i * bargmannAngularMode j := by
  ext z
  simp only [bargmannAngularMode, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, fourier_add]
  ring

theorem bargmannAngularMode_nsmul (i : ℤ × ℤ) (n : ℕ) :
    bargmannAngularMode (T:=T) (n • i) = (bargmannAngularMode i)^n := by
  induction n with
  | zero => simpa only [zero_nsmul,pow_zero] using bargmannAngularMode_zero (T:=T)
  | succ n ih => rw [succ_nsmul,bargmannAngularMode_add,ih,pow_succ]

/-- Each Taylor term of a character times a complex scalar is a
scalar multiple of the corresponding integer-frequency character. -/
theorem bargmannAngularMode_scaledTaylor (c : ℂ) (i : ℤ × ℤ) (n : ℕ) :
    (c • bargmannAngularMode (T:=T) i)^n =
      (c^n) • bargmannAngularMode (n • i) := by
  rw [bargmannAngularMode_nsmul,smul_pow]

#print axioms bargmannAngularMode_scaledTaylor

end
end Nuttall
