import Nuttall.DeficitIISaddlePrefactorLiteral
import Nuttall.DeficitIIPrefactorLog
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Exact logarithm of the same D17/D35
prefactor, with uniform derivative bounds
in both physical parameter directions. -/
theorem d42_physical_prefactor_log_bounds
    (B : ℝ)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    ∃ L : TempoParam → ℂ,
      AnalyticAt ℝ L (0,1) ∧

      ∃ N > 0, ∃ r > 0,

        ∀ p ∈ ball ((0,1):TempoParam) r,

          Complex.exp (L p) = d17P B (X p) ∧

          (L p).re = Real.log ‖d17P B (X p)‖ ∧

          HasFDerivAt
            (fun v => Real.log ‖d17P B (X v)‖)
            (Complex.reCLM.comp (fderiv ℝ L p))
            p ∧

          ‖fderiv ℝ L p (1,0)‖ ≤ N ∧
          ‖fderiv ℝ L p (0,1)‖ ≤ N ∧

          |(fderiv ℝ L p (1,0)).re| ≤ N ∧
          |(fderiv ℝ L p (0,1)).re| ≤ N := by

  let p0 : TempoParam := (0,1)

  let P (p : TempoParam) :=
    d17P B (X p)

  obtain ⟨hPa,_,hPne⟩ :=
    d17_prefactor_germ B hB X p0 hX hX0

  obtain ⟨L,hL,hExp,N,hN,hBound⟩ :=
    tempoPrefactor_local_log
      (P:=P) (p0:=p0) hPa hPne

  obtain ⟨r,hr,hBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (hExp.and hBound)

  refine ⟨L,hL,N,hN,r,hr,?_⟩

  intro p hp

  obtain ⟨hEp,hLd,hNorm⟩ :=
    hBall p hp

  -- Exact real logarithm, independently
  -- of any principal-log branch change.
  have hReal (v : TempoParam)
      (hv : v ∈ ball p0 r) :

      Real.log ‖P v‖ = (L v).re := by

    rw [← (hBall v hv).1,
      Complex.norm_exp,Real.log_exp]

  -- Equality on an open neighborhood,
  -- not merely equality at one point.
  have hEq :
      (fun v => Real.log ‖P v‖) =ᶠ[𝓝 p]
        (fun v => (L v).re) := by

    filter_upwards [
      isOpen_ball.mem_nhds hp]
      with v hv

    exact hReal v hv

  have hD :
      HasFDerivAt
        (fun v => (L v).re)
        (Complex.reCLM.comp (fderiv ℝ L p))
        p :=
    Complex.reCLM.hasFDerivAt.comp p
      hLd.hasFDerivAt

  have hActual :=
    hD.congr_of_eventuallyEq hEq

  -- Both coordinate directions have norm one.
  have he :
      ‖fderiv ℝ L p (1,0)‖ ≤ N := by

    exact
      ((fderiv ℝ L p).le_opNorm_of_le
        (show ‖((1,0):TempoParam)‖ ≤ 1 by
          norm_num [Prod.norm_def])).trans
        (by simpa using hNorm)

  have hl :
      ‖fderiv ℝ L p (0,1)‖ ≤ N := by

    exact
      ((fderiv ℝ L p).le_opNorm_of_le
        (show ‖((0,1):TempoParam)‖ ≤ 1 by
          norm_num [Prod.norm_def])).trans
        (by simpa using hNorm)

  exact ⟨hEp,(hReal p hp).symm,hActual,he,hl,
    (Complex.abs_re_le_norm _).trans he,
    (Complex.abs_re_le_norm _).trans hl⟩

end
end Nuttall.DeficitII
