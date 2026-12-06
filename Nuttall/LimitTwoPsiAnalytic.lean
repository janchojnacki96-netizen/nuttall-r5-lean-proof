import Nuttall.PointWitnessComplexActual
import Nuttall.PsiDerivatives
import Nuttall.LimitTwoNoConstantODE
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Local holomorphic primitives for the actual integrated theta kernel. -/

namespace Nuttall.LimitTwo

open Set Metric
open scoped Topology

private theorem ofReal_mem_ball {x t r : ℝ} (hx : x ∈ ball t r) :
    (x : ℂ) ∈ ball (t : ℂ) r := by
  simpa only [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] using hx

/-- All integration levels have a local holomorphic representative on the
same disk about any real point. Its real part suffices on the real axis. -/
theorem psi_local_holomorphic (m : ℕ) (t : ℝ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (t : ℂ) (1/8)) ∧
      EqOn (fun x : ℝ => (F (x : ℂ)).re) (psi m) (ball t (1/8)) := by
  induction m with
  | zero =>
    refine ⟨phiWitnessComplex, ?_, ?_⟩
    · intro z hz
      have hp : |z.im| ≤ ‖z - (t : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (t : ℂ))
      have hzr : ‖z - (t : ℂ)‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (analyticOnNhd_phiWitnessComplex z (by
        change |z.im| < (1/4 : ℝ)
        linarith)).differentiableAt.differentiableWithinAt
    · intro x _
      change (phiWitnessComplex (x : ℂ)).re = psi 0 x
      rw [phiWitnessComplex_ofReal, Complex.ofReal_re]
      rfl
  | succ m ih =>
    obtain ⟨F, hF, hFre⟩ := ih
    obtain ⟨G, hGt, hG⟩ := hF.neg.isExactOn_ball.with_val_at (t : ℂ) (psi (m+1) t : ℂ)
    have hGre (x : ℝ) (hx : x ∈ ball t (1/8)) :
        HasDerivAt (fun y : ℝ => (G (y : ℂ)).re) (-psi m x) x := by
      simpa only [Pi.neg_apply, Complex.neg_re, hFre hx] using
        (hG (x : ℂ) (ofReal_mem_ball hx)).real_of_complex
    refine ⟨G, fun z hz => (hG z hz).differentiableAt.differentiableWithinAt, ?_⟩
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball t (1/8)).isPreconnected
      (fun x hx => (hGre x hx).differentiableAt.differentiableWithinAt)
      (fun x _ => (psi_succ_hasDerivAt m x).differentiableAt.differentiableWithinAt)
    · intro x hx
      rw [(hGre x hx).deriv, (psi_succ_hasDerivAt m x).deriv]
    · exact mem_ball_self (by norm_num)
    · rw [hGt, Complex.ofReal_re]

/-- Every iterated tail integral of the theta kernel is real analytic,
including at points and derivative orders not covered by lowering the
integration level. -/
theorem analyticAt_psi (m : ℕ) (t : ℝ) : AnalyticAt ℝ (psi m) t := by
  obtain ⟨F, hF, hFre⟩ := psi_local_holomorphic m t
  have ha : AnalyticAt ℂ F (t : ℂ) :=
    hF.analyticAt (ball_mem_nhds _ (by norm_num))
  have har : AnalyticAt ℝ F (t : ℂ) := ha.restrictScalars
  have hb : AnalyticAt ℝ (fun x : ℝ => F (x : ℂ)) t :=
    har.comp (Complex.ofRealCLM.analyticAt t)
  have h : AnalyticAt ℝ (fun x : ℝ => (F (x : ℂ)).re) t :=
    AnalyticAt.comp (f := fun x : ℝ => F (x : ℂ)) (x := t)
      (Complex.reCLM.analyticAt (F (t : ℂ))) hb
  exact h.congr (Filter.Eventually.mono (ball_mem_nhds t (show 0 < (1/8 : ℝ) by norm_num)) hFre)

/-- All derivative functions of the actual kernel are real analytic. -/
theorem analyticAt_iteratedDeriv_psi (m k : ℕ) (t : ℝ) :
    AnalyticAt ℝ (iteratedDeriv k (psi m)) t := by
  rw [iteratedDeriv_eq_iterate]
  exact (analyticAt_psi m t).iterated_deriv k

/-- The excluded constant-coefficient ODE cannot even hold locally at any
strictly positive point: analyticity would give it on the whole half-line. -/
theorem psi_no_local_monic_constantODE {m N : ℕ} (hm : N ≤ m) (b : Fin N → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ¬ (iteratedDeriv N (psi m) =ᶠ[𝓝 t]
      fun s => ∑ i : Fin N, b i * iteratedDeriv i.val (psi m) s) := by
  intro hODE
  let R : ℝ → ℝ := fun s => iteratedDeriv N (psi m) s -
    ∑ i : Fin N, b i * iteratedDeriv i.val (psi m) s
  have ha : AnalyticOnNhd ℝ R (Ioi 0) := by
    intro x _
    apply (analyticAt_iteratedDeriv_psi m N x).sub
    exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin N)) fun i _ =>
      analyticAt_const.mul (analyticAt_iteratedDeriv_psi m i.val x)
  have he : R =ᶠ[𝓝 t] 0 := by
    filter_upwards [hODE] with x hx
    exact sub_eq_zero.mpr hx
  have hz := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi ht he
  exact psi_no_monic_constantODE hm b fun x hx => sub_eq_zero.mp (hz hx)

/-- The residual of a monic jet relation has a nonzero value in every
nonempty open set on the positive half-line. -/
theorem exists_nonzero_psi_jet_residual {m N : ℕ} (hm : N ≤ m) (b : Fin N → ℝ)
    {V : Set ℝ} (hV : IsOpen V) (hne : V.Nonempty) (hVpos : V ⊆ Ioi 0) :
    ∃ x ∈ V, iteratedDeriv N (psi m) x ≠
      ∑ i : Fin N, b i * iteratedDeriv i.val (psi m) x := by
  by_contra! h
  obtain ⟨x, hx⟩ := hne
  exact psi_no_local_monic_constantODE hm b (hVpos hx)
    (Filter.Eventually.mono (hV.mem_nhds hx) fun y hy => h y hy)

#print axioms analyticAt_psi
#print axioms analyticAt_iteratedDeriv_psi
#print axioms psi_no_local_monic_constantODE
#print axioms exists_nonzero_psi_jet_residual

end Nuttall.LimitTwo
