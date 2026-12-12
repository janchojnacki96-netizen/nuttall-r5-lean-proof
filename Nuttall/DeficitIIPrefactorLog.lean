import Nuttall.DeficitIISaddleActionFactor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Filter
open scoped Topology

noncomputable section

theorem tempoPrefactor_local_log
    {P : TempoParam → ℂ}
    {p0 : TempoParam}
    (hP : AnalyticAt ℝ P p0)
    (hP0 : P p0 ≠ 0) :
    ∃ L : TempoParam → ℂ,
      AnalyticAt ℝ L p0 ∧
      (∀ᶠ p in 𝓝 p0, Complex.exp (L p) = P p) ∧
      ∃ C > 0, ∀ᶠ p in 𝓝 p0,
        DifferentiableAt ℝ L p ∧
        ‖fderiv ℝ L p‖ ≤ C := by

  let V : TempoParam → ℂ :=
    fun p => P p / P p0

  have hV : AnalyticAt ℝ V p0 :=
    hP.div_const

  have hV0 : V p0 = 1 := by
    simp [V, hP0]

  have hslit : V p0 ∈ slitPlane := by
    rw [hV0]
    simp

  let L : TempoParam → ℂ :=
    fun p => Complex.log (P p0) + Complex.log (V p)

  have hL : AnalyticAt ℝ L p0 :=
    analyticAt_const.add
      (((analyticAt_clog hslit).restrictScalars
        (𝕜 := ℝ)).comp hV)

  have hNZ : ∀ᶠ p in 𝓝 p0, P p ≠ 0 :=
    hP.continuousAt.eventually_ne hP0

  have hExp :
      ∀ᶠ p in 𝓝 p0, Complex.exp (L p) = P p := by

    filter_upwards [hNZ] with p hp

    unfold L V
    rw [Complex.exp_add,
      Complex.exp_log hP0,
      Complex.exp_log (div_ne_zero hp hP0)]

    field_simp [hP0] <;> ring

  obtain ⟨C, hC, hbound⟩ :=
    tempoSaddle_remainder_uniform_C1 hL

  refine ⟨L, hL, hExp, C, hC, ?_⟩

  exact hbound.mono
    (fun p hp => ⟨hp.1, hp.2.2⟩)

end

end Nuttall.DeficitII
