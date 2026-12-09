import Nuttall.LimitTwoMellinVertical
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Ordinary time derivatives of each fixed-line inversion. This is
an exact Mellin identity, not a saddle-uniform error estimate. -/
namespace Nuttall.LimitTwo
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable def mellinLinePoint (σ y : ℝ) : ℂ := (σ:ℂ)+(y:ℂ)*Complex.I

theorem mellinLinePoint_re (σ y : ℝ) : (mellinLinePoint σ y).re=σ := by
  simp [mellinLinePoint]

theorem continuous_mellinLinePoint (σ : ℝ) : Continuous (mellinLinePoint σ) := by
  unfold mellinLinePoint
  fun_prop

noncomputable def mellinLineTimeIntegral (σ : ℝ) (A : ℂ → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  (1/(2*Real.pi):ℝ) • ∫ y : ℝ,
    (mellinLinePoint σ y)^k*A (mellinLinePoint σ y)*
      Complex.exp (mellinLinePoint σ y*(t:ℂ))

private theorem norm_exp_linePoint_mul (σ y t : ℝ) :
    ‖Complex.exp (mellinLinePoint σ y*(t:ℂ))‖ = Real.exp (σ*t) := by
  simp [Complex.norm_exp,Complex.mul_re,mellinLinePoint_re]

private theorem hasDerivAt_exp_linePoint_mul (σ y t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (mellinLinePoint σ y*(x:ℂ)))
      (Complex.exp (mellinLinePoint σ y*(t:ℂ))*mellinLinePoint σ y) t := by
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
    ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (mellinLinePoint σ y)).cexp

/-- Fixed-line dominated differentiation. The two stated integrability
hypotheses are sufficient; no regularity of a variable choice of line,
mask, or frozen coefficients is asserted here. -/
theorem mellinLineTimeIntegral_hasDerivAt_succ {σ : ℝ} {A : ℂ → ℂ} {k : ℕ}
    (hA : Continuous (fun y => A (mellinLinePoint σ y)))
    (hi : Complex.VerticalIntegrable (fun z => z^k*A z) σ)
    (hi' : Complex.VerticalIntegrable (fun z => z^(k+1)*A z) σ) (t : ℝ) :
    HasDerivAt (mellinLineTimeIntegral σ A k) (mellinLineTimeIntegral σ A (k+1) t) t := by
  let L := mellinLinePoint σ
  let f (k : ℕ) (x y : ℝ) := (L y)^k*A (L y)*Complex.exp (L y*(x:ℂ))
  have hL : Continuous L := continuous_mellinLinePoint σ
  have hf (k : ℕ) (x : ℝ) : Continuous (f k x) := by
    exact ((hL.pow k).mul hA).mul ((hL.mul continuous_const).cexp)
  have hInt0 : Integrable (f k t) := by
    refine ((hi.norm).const_mul (Real.exp (σ*t))).mono' (hf k t).aestronglyMeasurable ?_
    filter_upwards with y
    change ‖f k t y‖ ≤ Real.exp (σ*t)*‖(L y)^k*A (L y)‖
    rw [show ‖f k t y‖ = ‖(L y)^k*A (L y)‖*Real.exp (σ*t) by
      unfold f; rw [norm_mul,norm_exp_linePoint_mul],mul_comm]
  let S := Ioo (t-1) (t+1)
  have hS : S ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  let M (y : ℝ) := Real.exp (|σ| *(|t|+1))*‖(L y)^(k+1)*A (L y)‖
  have hM : Integrable M := (hi'.norm).const_mul _
  have hNorm (x : ℝ) (hx : x ∈ S) (y : ℝ) : ‖f (k+1) x y‖ ≤ M y := by
    have hxt : |x-t| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hx' : |x| ≤ |t|+1 := by
      have h := abs_add_le (x-t) t
      rw [sub_add_cancel] at h
      linarith only [h,hxt]
    have hσx : σ*x ≤ |σ| *(|t|+1) := calc
      _ ≤ |σ*x| := le_abs_self _
      _ = |σ| *|x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
    unfold M f
    rw [norm_mul,norm_exp_linePoint_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hσx) (norm_nonneg _)
  have hD (x y : ℝ) : HasDerivAt (fun w => f k w y) (f (k+1) x y) x := by
    convert (hasDerivAt_exp_linePoint_mul σ y x).const_mul ((L y)^k*A (L y)) using 1
    unfold f L
    rw [pow_succ]
    ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun x => (hf k x).aestronglyMeasurable) hInt0
    (hf (k+1) t).aestronglyMeasurable (Eventually.of_forall fun y x hx => hNorm x hx y)
    hM (Eventually.of_forall fun y x _ => hD x y)
  exact H.2.const_smul (1/(2*Real.pi):ℝ)

private theorem mellinLineTimeIntegral_eq_mellinInv (σ : ℝ) (A : ℂ → ℂ) (t : ℝ) :
    mellinLineTimeIntegral σ A 0 t = mellinInv σ A (Real.exp (-t)) := by
  unfold mellinLineTimeIntegral mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  let z := mellinLinePoint σ y
  have h : ((Real.exp (-t):ℝ):ℂ)^(-z) = Complex.exp (z*(t:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    push_cast
    congr 1
    ring
  change z^0*A z*Complex.exp (z*(t:ℂ)) = ((Real.exp (-t):ℝ):ℂ)^(-z) • A z
  rw [h,pow_zero,one_mul,smul_eq_mul,mul_comm]

/-- Every ordinary derivative of the actual theta mode is obtained
by multiplying the exact Mellin factor by z^k before inversion. -/
theorem mellinLineTimeIntegral_phiSummand_deriv {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 5) (k : ℕ) (t : ℝ) :
    mellinLineTimeIntegral σ (mellinModeFactor ((n:ℝ)^2*Real.pi)) k t =
      iteratedDeriv k (fun x => (W5.phiSummand n x:ℂ)) t := by
  let Z : ℝ := (n:ℝ)^2*Real.pi
  have hZ : 0 < Z := by unfold Z; positivity
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_zero,mellinLineTimeIntegral_eq_mellinInv]
    exact mellinInv_phiSummand_negLog hn hσ t
  | succ k ih =>
    rw [iteratedDeriv_succ,← funext ih]
    exact (mellinLineTimeIntegral_hasDerivAt_succ
      (continuous_mellinModeFactor_on_line hZ hσ)
      (mellinModeFactor_vertical_pow_integrable hZ hσ k)
      (mellinModeFactor_vertical_pow_integrable hZ hσ (k+1)) t).deriv.symm

/-- The same identity with the actual real ordinary derivative
coerced only after differentiating. -/
theorem mellinLineTimeIntegral_phiSummand_realDeriv {n : ℕ} (hn : 0 < n) {σ : ℝ}
    (hσ : σ < 5) (k : ℕ) (t : ℝ) :
    mellinLineTimeIntegral σ (mellinModeFactor ((n:ℝ)^2*Real.pi)) k t =
      Complex.ofReal (iteratedDeriv k (W5.phiSummand n) t) := by
  rw [mellinLineTimeIntegral_phiSummand_deriv hn hσ]
  have hf : ContDiff ℝ ∞ (W5.phiSummand n) := by unfold W5.phiSummand; fun_prop
  have H (k : ℕ) (x : ℝ) :
      iteratedDeriv k (fun x => (W5.phiSummand n x:ℂ)) x =
        Complex.ofReal (iteratedDeriv k (W5.phiSummand n) x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ,funext ih,iteratedDeriv_succ]
      have hD : DifferentiableAt ℝ (iteratedDeriv k (W5.phiSummand n)) x :=
        (ContDiff.differentiable_iteratedDeriv k hf (mod_cast ENat.natCast_lt_top k)).differentiableAt
      exact hD.hasDerivAt.ofReal_comp.deriv
  exact H k t

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinLineTimeIntegral_hasDerivAt_succ
#print axioms Nuttall.LimitTwo.mellinLineTimeIntegral_phiSummand_deriv

#print axioms Nuttall.LimitTwo.mellinLineTimeIntegral_phiSummand_realDeriv
