import Nuttall.DeficitIIFirstModeFarStoppedRowRealAnalytic
import Nuttall.DeficitIIFirstModeHomogeneousTerminal

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Bornology Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

namespace FirstModeRankInput

set_option maxHeartbeats 4500000 in
/-- The actual homogeneous row is continuously extendible at
each sufficiently far positive real point. This uses the integer
phase and the same outer selector, not a second row. -/
theorem stoppedH_eventually_continuous_on_real_exterior
    {q p : ℕ} {d ε x₀ : ℝ} (P : FirstModeRankInput q p d ε x₀)
    {η B K : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData P.a P.b P.Xr P.L η B K P.χ (deriv P.χ) (firstModeLog d) U V W)
    (hCross : 0 < P.χ 0) (haPhys : P.a = P.u-P.h) (hd : 0 < d)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam P.G.E P.G.Q false)
      (d8ActualStoppedLensSeam P.G.E P.G.Q true), y ∈ Icc (-P.b) P.b ∧
        ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa P.G.E P.G.Q (ε^8) P.χ bank y-P.χ y| ≤
          max (P.G.Q.c₁/P.G.Q.m) 1*(ε^8))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p P.a P.b d ε P.χ c)) :
    ∀ᶠ x : ℝ in atTop, ContinuousAt (P.stoppedH c) (x:ℂ) := by
  have hA (j : Fin 2) := firstMode_stopped_far_analytic_real_off_source
    (R:=P.R) (ρ:=ε^8) P.G HS P.hu P.hh hCross haPhys P.hb₂ P.hDegree c P.ell hI P.cutBound hMid j
  have hAll := Filter.eventually_all.mpr hA
  rw [← Metric.cobounded_eq_cocompact] at hAll
  obtain ⟨r,_,hFar⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hAll
  filter_upwards [eventually_gt_atTop r,eventually_gt_atTop P.Kmax,
    eventually_gt_atTop P.a] with x hx hK ha
  have hnorm : x ≤ ‖(x:ℂ)‖ := by simpa only [Complex.ofReal_re] using Complex.re_le_norm (x:ℂ)
  have hBig : (x:ℂ) ∈ (ball (0:ℂ) r)ᶜ := by
    rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
    exact hx.le.trans hnorm
  have hSource : (x:ℂ) ∉ Set.range (physicalMomentPoint P.a P.b P.χ) := by
    rw [physicalMomentPoint_range_eq ⟨P.graph.left_end,P.graph.right_end⟩]
    intro he
    rcases he with hk|hr
    · exact (not_le_of_gt hK) (hnorm.trans (P.cutBound _ hk))
    · have hEq : x=P.a := by simpa only [Complex.ofReal_re] using hr.1
      exact ha.ne' hEq
  have hc : ContinuousAt (fun z => (P.stoppedH c z).ofLp) (x:ℂ) :=
    continuousAt_pi.2 (fun j => (hFar hBig j hSource (by simp)).continuousAt)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.comp hc

end FirstModeRankInput
end
end Nuttall.DeficitII
