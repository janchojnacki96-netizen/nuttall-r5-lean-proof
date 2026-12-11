import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall.DeficitI
open Complex Set Filter
open scoped Topology

/-- The real arcsine in the actual turn is analytic on its strict
guard, via the principal logarithm of the right unit semicircle. -/
theorem real_arcsin_analyticAt_interior {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) : AnalyticAt ℝ Real.arcsin x := by
  let S : ℝ→ℝ := fun t => Real.exp (Real.log (1-t^2)*(1/2:ℝ))
  let W : ℝ→ℂ := fun t => (S t:ℂ)+(t:ℂ)*I
  have hPos (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < 1-t^2 := by
    have h := mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])
    nlinarith only [h]
  have hS : AnalyticAt ℝ S x := by
    let g : ℝ → ℝ := fun t => 1-t^2
    have hg : AnalyticAt ℝ g x := by dsimp only [g]; fun_prop
    have hLog : AnalyticAt ℝ Real.log (g x) := analyticAt_log (hPos x hx)
    have hL : AnalyticAt ℝ (fun t : ℝ => Real.log (1-t^2)) x := hLog.comp hg
    exact (hL.mul analyticAt_const).rexp'
  have hW : AnalyticAt ℝ W x := by
    have hC : AnalyticAt ℝ (fun t : ℝ => (S t:ℂ)) x :=
      (Complex.ofRealCLM.analyticAt (S x)).comp hS
    exact hC.add ((Complex.ofRealCLM.analyticAt x).mul analyticAt_const)
  have hWs : W x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have hRe : (W x).re = S x := by
      simp only [W,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [hRe]
    exact Real.exp_pos _
  have hL : AnalyticAt ℝ (fun t => Complex.log (W t)) x :=
    ((analyticAt_clog hWs).restrictScalars).comp hW
  have hA : AnalyticAt ℝ (fun t => (Complex.log (W t)).im) x := by
    let logW : ℝ→ℂ := fun t => Complex.log (W t)
    have hI : AnalyticAt ℝ (fun z : ℂ => z.im) (logW x) := Complex.imCLM.analyticAt _
    change AnalyticAt ℝ ((fun z : ℂ => z.im) ∘ logW) x
    have hLW : AnalyticAt ℝ logW x := hL
    exact hI.comp hLW
  apply hA.congr
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have hSqrt : S t=Real.sqrt (1-t^2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hPos t ht)]
  let v := (Real.arcsin t:ℂ)*I
  have hv : v.im=Real.arcsin t := by simp [v, Complex.mul_im]
  have hExp : W t=Complex.exp v := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos,hv]
    have hvr : v.re=0 := by simp [v,Complex.mul_re]
    simp only [W,hvr,Complex.ofReal_zero,Complex.exp_zero,one_mul,hSqrt,
      ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_arcsin,Real.sin_arcsin ht.1.le ht.2.le]
  have hLow : -Real.pi < v.im := by
    rw [hv]
    linarith [Real.neg_pi_div_two_le_arcsin t,Real.pi_pos]
  have hHigh : v.im ≤ Real.pi := by
    rw [hv]
    linarith [Real.arcsin_le_pi_div_two t,Real.pi_pos]
  rw [hExp,Complex.log_exp hLow hHigh,hv]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.real_arcsin_analyticAt_interior
