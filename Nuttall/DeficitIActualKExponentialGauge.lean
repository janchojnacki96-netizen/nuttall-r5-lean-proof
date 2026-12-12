import Nuttall.DeficitIActualKComplementaryLogGuards
import Nuttall.DeficitIPhysicalUpperVerticalGSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Nuttall.DeficitI
open Complex Set PhysicalPhaseAdapter
noncomputable section

/-- Branch-free evaluation of exp(qG) whenever qλ is an integer.
Only log(1-v) remains; the potentially discontinuous log v is
exactly absorbed into a natural power. -/
theorem actual_localG_exp_eq_inv_power
    {q p : ℕ} {u h R lam ε : ℝ} {w v : ℂ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (hv : v≠0) :
    Complex.exp ((q:ℂ)*localG u h R lam ε w v) =
      Complex.exp ((q:ℂ)*((((2/R-ε)*u:ℝ):ℂ)*v +
        (2-(ε:ℂ)*w)*Complex.log (1-v) + (lam*Real.log h:ℝ) - (ε*h:ℝ))) /
        v^p := by
  have hDeg : (q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hDegree
  let A : ℂ := (((2/R-ε)*u:ℝ):ℂ)*v + (2-(ε:ℂ)*w)*Complex.log (1-v) +
    (lam*Real.log h:ℝ) - (ε*h:ℝ)
  have hAlg : (q:ℂ)*localG u h R lam ε w v=(q:ℂ)*A-(p:ℂ)*Complex.log v := by
    unfold localG A
    linear_combination -(Complex.log v)*hDeg
  change _ = Complex.exp ((q:ℂ)*A)/v^p
  rw [hAlg,Complex.exp_sub]
  simp only [Complex.exp_nat_mul,Complex.exp_log hv]

/-- Ordinary logarithm addition on the two actual complementary
factors. Their right-half-plane signs are proved, not assumed. -/
theorem actual_K_complementary_logs
    {u h : ℝ} {w v₁ v₂ : ℂ} (hu : 0 < u) (hh : 0 < h) (hw : 0 < w.re)
    (hvp : v₁*v₂= -(h:ℂ)/(u:ℂ))
    (hprod : (1-v₁)*(1-v₂)=w/(u:ℂ)) :
    Complex.log (1-v₁)+Complex.log (1-v₂)=Complex.log w-(Real.log u:ℂ) := by
  let x := 1-v₁
  let y := 1-v₂
  have hxy : (x-1)*(y-1)= -((h/u:ℝ):ℂ) := by
    unfold x y
    rw [Complex.ofReal_div]
    linear_combination hvp
  have hp : 0 < (x*y).re := by
    change 0 < ((1-v₁)*(1-v₂)).re
    rw [hprod,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hw (inv_pos.mpr hu)
  obtain ⟨hx,hy⟩ := right_real_part_of_complementary_saddle_factors (div_pos hh hu) hxy hp
  have hxn : x≠0 := fun he => hx.ne' (by rw [he,Complex.zero_re])
  have hyn : y≠0 := fun he => hy.ne' (by rw [he,Complex.zero_re])
  have har := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have has := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  have ha : x.arg+y.arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [har.1,has.1],by linarith [har.2,has.2]⟩
  have hpl := (Complex.log_mul_eq_add_log_iff hxn hyn).mpr ha
  have hn : w≠0 := fun he => hw.ne' (by rw [he,Complex.zero_re])
  have huC : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hwu : w=(u:ℂ)*(w/(u:ℂ)) := by field_simp [huC]
  have hLog := (congrArg Complex.log hwu).trans (Complex.log_ofReal_mul hu (div_ne_zero hn huC))
  change Complex.log x+Complex.log y=_
  rw [← hpl,show x*y=w/(u:ℂ) from hprod,hLog]
  ring

/-- Signed exponential G-sum on actual K. The two logs of v need not
satisfy an additive principal-branch identity. Integer qλ, rather than
a branch choice, makes the remaining multiplicative identity exact. -/
theorem actual_K_two_sheet_exp_gauge
    {q p : ℕ} {a u h R lam ε C : ℝ} {w v₁ v₂ : ℂ}
    (hu : 0 < u) (hh : 0 < h) (hw : 0 < w.re)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hvp : v₁*v₂= -(h:ℂ)/(u:ℂ))
    (hprod : (1-v₁)*(1-v₂)=w/(u:ℂ))
    (hsum : (u:ℂ)*(v₁+v₂)=(a:ℂ)-w)
    (hR : 2/R=1+ε*(Real.log u+1-C)) :
    Complex.exp ((q:ℂ)*(localG u h R lam ε w v₁+localG u h R lam ε w v₂-
      upperVerticalGConstant a u h R lam ε)) =
      Complex.exp ((q:ℂ)*upperVerticalPotential C ε w) := by
  let L := (Real.log h:ℂ)-(Real.log u:ℂ)-(Real.pi:ℂ)*I
  let J := Complex.log v₁+Complex.log v₂-L
  have hL := actual_K_complementary_logs hu hh hw hvp hprod
  have hn : -(h:ℂ)/(u:ℂ)≠0 := div_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne')) (Complex.ofReal_ne_zero.mpr hu.ne')
  have h₁ : v₁≠0 := fun e => hn (by rw [← hvp,e,zero_mul])
  have h₂ : v₂≠0 := fun e => hn (by rw [← hvp,e,mul_zero])
  have hEL : Complex.exp L= -(h:ℂ)/(u:ℂ) := by
    dsimp only [L]
    rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_pi_mul_I,
      ← Complex.ofReal_exp,← Complex.ofReal_exp,Real.exp_log hh,Real.exp_log hu]
    ring_nf
  have hEJ : Complex.exp J=1 := by
    dsimp only [J]
    rw [Complex.exp_sub,Complex.exp_add,Complex.exp_log h₁,Complex.exp_log h₂,hEL,hvp,
      div_self hn]
  have hRc : (2:ℂ)/(R:ℂ)=1+(ε:ℂ)*((Real.log u:ℂ)+1-(C:ℂ)) := by exact_mod_cast hR
  have hDc : (q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hDegree
  have hSum :
      (q:ℂ)*(localG u h R lam ε w v₁+localG u h R lam ε w v₂-
        upperVerticalGConstant a u h R lam ε) =
      (q:ℂ)*upperVerticalPotential C ε w-(p:ℂ)*J := by
    unfold localG upperVerticalPotential upperVerticalGConstant J L
    push_cast
    linear_combination (q:ℂ)*(((2:ℂ)/(R:ℂ)-(ε:ℂ))*hsum +
      (2-(ε:ℂ)*w)*hL-w*hRc) -
      (Complex.log v₁+Complex.log v₂-((Real.log h:ℂ)-(Real.log u:ℂ)-(Real.pi:ℂ)*I))*hDc
  rw [hSum,Complex.exp_sub]
  simp only [Complex.exp_nat_mul,hEJ,one_pow,div_one]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_localG_exp_eq_inv_power
#print axioms Nuttall.DeficitI.actual_K_complementary_logs
#print axioms Nuttall.DeficitI.actual_K_two_sheet_exp_gauge
