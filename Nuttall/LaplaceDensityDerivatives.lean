import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Nuttall

open MeasureTheory Set Filter
open scoped Topology

/-- Uniform local domination of the polynomially weighted Laplace density. -/
theorem pow_mul_neg_exp_le_factorial {a x t : ℝ} (ha : 0 < a) (hx : a ≤ x)
    (ht : 0 ≤ t) (n : ℕ) :
    t^n*Real.exp (-x*t) ≤ (n.factorial:ℝ)/a^n := by
  have hn : (0:ℝ)<n.factorial := by positivity
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (a*t) (mul_nonneg ha.le ht) n)
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  calc
    _ = (a*t)^n*Real.exp (-x*t) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (a*t)*(n.factorial:ℝ))*Real.exp (-x*t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = (n.factorial:ℝ)*Real.exp ((a-x)*t) := by
      rw [sub_mul,sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right hn.le
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ht)

noncomputable def weightedLaplaceDensity (f : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ),(-t)^n*Real.exp (-s*t)*f t

theorem weightedLaplaceDensity_hasDerivAt {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) (n : ℕ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (weightedLaplaceDensity f n) (weightedLaplaceDensity f (n+1) s) s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  let a := s/2
  have ha : 0<a := half_pos hs
  have has : a<s := half_lt_self hs
  let F (k : ℕ) (x t : ℝ) := (-t)^k*Real.exp (-x*t)*f t
  let bound (k : ℕ) (t : ℝ) := ((k.factorial:ℝ)/a^k)*‖f t‖
  have hB (k : ℕ) : Integrable (bound k) μ := hi.norm.const_mul _
  have hF (k : ℕ) (x : ℝ) : Measurable (F k x) := by dsimp [F]; fun_prop
  have hDom (k : ℕ) {x t : ℝ} (hx : a ≤ x) (ht : 0 ≤ t) :
      ‖F k x t‖ ≤ bound k t := by
    simp only [F,bound,norm_mul,Real.norm_eq_abs,abs_pow,abs_neg,abs_of_nonneg ht,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (pow_mul_neg_exp_le_factorial ha hx ht k) (abs_nonneg _)
  have hInt : Integrable (F n s) μ := by
    refine (hB n).mono' (hF n s).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hDom n has.le ht.le
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=F n) (F':=F (n+1)) (bound:=bound (n+1))
    (Ioi_mem_nhds has) (Eventually.of_forall fun x => (hF n x).aestronglyMeasurable)
    hInt (hF (n+1) s).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht x hx => hDom (n+1) hx.le ht.le)
    (hB (n+1)) (Eventually.of_forall fun t x _ => by
      have h := (((hasDerivAt_neg x).mul_const t).exp.const_mul ((-t)^n)).mul_const (f t)
      convert h using 1 <;> simp only [F, pow_succ] <;> ring)
  exact H.2

/-- The nth positive-side derivative of the transform is the corresponding
exponentially damped signed moment. At s=0 one still needs convergence. -/
theorem iteratedDeriv_laplaceDensity {f : ℝ → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (Ioi (0:ℝ)) volume) (n : ℕ) {s : ℝ} (hs : 0<s) :
    iteratedDeriv n (weightedLaplaceDensity f 0) s = weightedLaplaceDensity f n s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have H : iteratedDeriv n (weightedLaplaceDensity f 0) =ᶠ[𝓝 s] weightedLaplaceDensity f n := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      exact ih hx
    exact ((weightedLaplaceDensity_hasDerivAt hf hi n hs).congr_of_eventuallyEq H).deriv

#print axioms iteratedDeriv_laplaceDensity

end Nuttall
