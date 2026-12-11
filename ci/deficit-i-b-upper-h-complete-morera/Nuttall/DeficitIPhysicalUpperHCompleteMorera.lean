import Nuttall.DeficitIPhysicalVerticalSeamCoherentCompletion
import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge

/-! Final local interface: shrink to a common open physical disk, fill
the seam using the ordinary extensions certified at all nearby centers,
then apply Morera to the literal same west/east analytic branches. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology Matrix
noncomputable section

theorem physical_upper_H_local_completion_analytic
    {a : ℝ} {w₀ : ℂ} {Sraw Wraw Eraw : ℂ → Matrix (Fin 1) (Fin 2) ℂ}
    {r : ℝ} (hr : 0 < r)
    (hW : ∀ i j, AnalyticOnNhd ℂ (fun z => Wraw z i j)
      (ball w₀ r ∩ {z : ℂ | z.re<a}))
    (hE : ∀ i j, AnalyticOnNhd ℂ (fun z => Eraw z i j)
      (ball w₀ r ∩ {z : ℂ | a<z.re}))
    (hEq : ∀ᶠ z in 𝓝 w₀,
      (z.re<a → Sraw z=Wraw z) ∧ (a<z.re → Sraw z=Eraw z))
    (hSeam : ∀ᶠ z in 𝓝 w₀, z.re=a →
      ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ, ContinuousAt H z ∧
        ∀ᶠ w in 𝓝 z, w.re≠a → H w=Sraw w) :
    ∃ r' > 0, ∃ H : ℂ → Matrix (Fin 1) (Fin 2) ℂ,
      ContinuousOn H (ball w₀ r') ∧
      (∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) (ball w₀ r')) ∧
      EqOn H Sraw (ball w₀ r' ∩ {z : ℂ | z.re≠a}) := by
  have hBall : ∀ᶠ z in 𝓝 w₀, z∈ball w₀ r := ball_mem_nhds _ hr
  obtain ⟨r',hr',hNear⟩ := Metric.eventually_nhds_iff_ball.mp (hBall.and (hEq.and hSeam))
  let U := ball w₀ r'
  let West := {z : ℂ | z.re<a}
  let East := {z : ℂ | a<z.re}
  let Off := {z : ℂ | z.re≠a}
  have hWP (i : Fin 1) (j : Fin 2) :
      AnalyticOnNhd ℂ (fun z => Wraw z i j) (U ∩ West) :=
    (hW i j).mono (fun z hz => ⟨(hNear z hz.1).1,hz.2⟩)
  have hEP (i : Fin 1) (j : Fin 2) :
      AnalyticOnNhd ℂ (fun z => Eraw z i j) (U ∩ East) :=
    (hE i j).mono (fun z hz => ⟨(hNear z hz.1).1,hz.2⟩)
  have hEqW : EqOn Sraw Wraw (U ∩ West) := fun z hz => (hNear z hz.1).2.1.1 hz.2
  have hEqE : EqOn Sraw Eraw (U ∩ East) := fun z hz => (hNear z hz.1).2.1.2 hz.2
  have hContW : ContinuousOn Sraw (U ∩ West) := by
    apply ContinuousOn.congr _ hEqW
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hWP i j).continuousOn
  have hContE : ContinuousOn Sraw (U ∩ East) := by
    apply ContinuousOn.congr _ hEqE
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hEP i j).continuousOn
  have hContOff : ContinuousOn Sraw (U ∩ Off) := by
    intro z hz
    rcases lt_or_gt_of_ne hz.2 with hlt|hlt
    · have hOpen : IsOpen (U ∩ West) := isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
      exact ((hContW z ⟨hz.1,hlt⟩).continuousAt (hOpen.mem_nhds ⟨hz.1,hlt⟩)).continuousWithinAt
    · have hOpen : IsOpen (U ∩ East) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      exact ((hContE z ⟨hz.1,hlt⟩).continuousAt (hOpen.mem_nhds ⟨hz.1,hlt⟩)).continuousWithinAt
  obtain ⟨H,hH,hAgree⟩ :=
    continuous_open_vertical_seam_completion isOpen_ball hContOff
      (fun z hz => (hNear z hz).2.2)
  have hHa (i : Fin 1) (j : Fin 2) : ContinuousOn (fun z => H z i j) U :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hH)
  have hAW : EqOn H Wraw (U ∩ West) :=
    fun z hz => (hAgree ⟨hz.1,ne_of_lt hz.2⟩).trans (hEqW hz)
  have hAE : EqOn H Eraw (U ∩ East) :=
    fun z hz => (hAgree ⟨hz.1,ne_of_gt hz.2⟩).trans (hEqE hz)
  exact ⟨r',hr',H,hH,
    fun i j => upper_exit_H_entry_analyticOnNhd_of_completed_seam
      isOpen_ball hHa hWP hEP hAW hAE i j,
    hAgree⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_H_local_completion_analytic
