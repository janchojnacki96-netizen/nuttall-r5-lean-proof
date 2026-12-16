import Nuttall.DeficitIIFirstModePhysicalUpperAiryOnCircle
import Nuttall.DeficitIActualStoppedOuterActiveLabelCutTube

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI
open LensCommonCollar PhysicalCutClearance TruncatedDeformation CurvedRoot SzegoLocalTubeBound
noncomputable section

/-- On either signed physical endpoint circle the entire disk is in the
first-mode log domain whenever the same Szegő tube has radius Mρ
with M > 1. Away from the actual sector curves the very same chart
also gives the regular angular data needed by the selected lens row. -/
theorem firstMode_circle_chart_and_log_guards
    {ρ a b d Xr L η B G dlo dhi M σ : ℝ} {χ : ℝ → ℝ} {A w : ℂ}
    {Lc chart F₁ F₂ : ℂ → ℂ} {W : Set ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A chart F₁ F₂ D.Z D.Z₁ σ)
    (hChart : chart = fun z => Lc (z-A))
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hw : ‖w-A‖=ρ)
    (hBad : w∉d8InternalAirySectorInterfaces D Q.C₁ ρ) :
    ContinuousAt chart w ∧ chart w∈slitPlane ∧
      (chart w).arg≠2*Real.pi/3 ∧ (chart w).arg≠ -(2*Real.pi/3) ∧
      w∈firstModeLogDomain d := by
  have hwClosed : w∈closedBall A ρ := by
    rw [mem_closedBall,dist_eq_norm,hw] <;> exact le_rfl
  have hwR : w∈closedBall A Q.R := closedBall_subset_closedBall hρR hwClosed
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hwM : Lc (w-A)∈closedBall (0:ℂ) Q.S := by
    rw [← show chart w = Lc (w-A) by rw [hChart],mem_closedBall,dist_zero_right]
    exact (C.forward_norm_le_dist_tip hwR).trans (by rw [hw]; exact hρS)
  have hG := d8ActualModel_sector_guards_of_offInternalInterfaces D hρ hdhi hC hρR hS
    hwClosed hwM hBad
  change Lc (w-A)∈slitPlane ∧ (Lc (w-A)).arg≠0 ∧
    (Lc (w-A)).arg≠2*Real.pi/3 ∧ (Lc (w-A)).arg≠ -(2*Real.pi/3) at hG
  have hGuard : chart w∈slitPlane ∧ (chart w).arg≠0 ∧
    (chart w).arg≠2*Real.pi/3 ∧ (chart w).arg≠ -(2*Real.pi/3) := by
    simpa only [hChart] using hG
  have hA : A∈curvedCut b χ := by
    simpa only [Complex.ofReal_zero,neg_zero,D.zero] using hAxis 0 ⟨le_rfl,hS⟩
  have hDom : w∈firstModeLogDomain d := by
    apply HS.tube_subset
    change infDist w (curvedCut b χ)<M*ρ
    have hh := infDist_le_dist_of_mem hA (x:=w)
    rw [dist_eq_norm,hw] at hh
    exact hh.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  exact ⟨(C.forward w hwR).1.continuousAt,hGuard.1,hGuard.2.2.1,hGuard.2.2.2,hDom⟩

end
end Nuttall.DeficitII
