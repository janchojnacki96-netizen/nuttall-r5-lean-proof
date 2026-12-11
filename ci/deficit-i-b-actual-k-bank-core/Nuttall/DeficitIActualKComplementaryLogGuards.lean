import Nuttall.DeficitIPhysicalPhaseAdapter
import Mathlib.Tactic

namespace Nuttall.DeficitI
open Complex
noncomputable section

/-- The complementary logarithm factors of the two physical roots
both lie in the right half-plane whenever w does. Thus the
log(1-v₊)+log(1-v₋) addition has no hidden winding in actual K. -/
theorem right_real_part_of_complementary_saddle_factors
    {x y : ℂ} {k : ℝ} (hk : 0 < k)
    (hxy : (x-1)*(y-1)=-(k:ℂ)) (hp : 0 < (x*y).re) :
    0 < x.re ∧ 0 < y.re := by
  have oneSide {a b : ℂ} (h : (a-1)*(b-1)=-(k:ℂ))
      (hProd : 0 < (a*b).re) : 0 < a.re := by
    by_contra! H
    let z := 1-a
    have hz : 1 ≤ z.re := by dsimp only [z]; rw [Complex.sub_re,Complex.one_re]; linarith
    have hn : z ≠ 0 := by
      intro e
      rw [e,Complex.zero_re] at hz
      linarith
    have hEq : z*(b-1)=(k:ℂ) := by
      change (1-a)*(b-1)=(k:ℂ)
      linear_combination -h
    have hB : b=1+(k:ℂ)/z := by
      have hb : b-1=(k:ℂ)/z := (eq_div_iff hn).mpr (by simpa only [mul_comm] using hEq)
      linear_combination hb
    have hZsq : z.re ≤ Complex.normSq z := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg z.im,mul_nonneg (sub_nonneg.mpr hz) (by linarith : 0≤z.re)]
    have hinv : (z⁻¹).re ≤ 1 := by
      rw [Complex.inv_re]
      exact (div_le_iff₀ (Complex.normSq_pos.mpr hn)).mpr (by simpa only [one_mul] using hZsq)
    have hAz : a/z=z⁻¹-1 := by
      apply (div_eq_iff hn).mpr
      rw [sub_mul,inv_mul_cancel₀ hn,one_mul]
      dsimp only [z]
      ring
    have hAzR : (a/z).re ≤ 0 := by
      rw [hAz,Complex.sub_re,Complex.one_re]
      linarith
    have hAB : a*b=a+(k:ℂ)*(a/z) := by
      rw [hB,mul_add,mul_one]
      simp only [div_eq_mul_inv,mul_assoc]
      rw [mul_left_comm]
    rw [hAB,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hProd
    linarith [mul_nonpos_of_nonneg_of_nonpos hk.le hAzR]
  have hswap : (y-1)*(x-1)=-(k:ℂ) := (mul_comm _ _).trans hxy
  have hpos : 0 < (y*x).re := by rwa [mul_comm y x]
  exact ⟨oneSide hxy hp,oneSide (a:=y) (b:=x) hswap hpos⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.right_real_part_of_complementary_saddle_factors
