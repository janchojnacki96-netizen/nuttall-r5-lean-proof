import Nuttall.DeficitIMellinActualExteriorTails

/-! Off-cut continuity of the actual exterior inverse uses the
old global Szegő theorem. The same HT/HS supplies a bounded
convex verification neighborhood for the same physical log; the
defining compact weighted integral is unchanged. -/
namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.OuterModel Nuttall.DeficitI.JumpAlgebra Nuttall.DeficitI.OuterLog
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

/-- The actual physical weight log admits the older convex Szegő
data on a bounded verification domain containing the same cut.
The closed verification set stays strictly within the analytic
weight domain by the actual guarded margin. -/
theorem actual_mellin_szegoFunction_analytic_off_cut
    {a b Xr δ Kmax d ρ M L η B G : ℝ} {χ χ' : ℝ→ℝ} {U V W : Set ℂ}
    (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W) :
    AnalyticOnNhd ℂ (szegoFunction a b χ χ' (weightLog d)) (curvedCut b χ)ᶜ := by
  have ha : 0<a/2 := by
    by_contra! hn
    have hn' : d*(a/2-ρ)≤0 := mul_nonpos_of_nonneg_of_nonpos hd.le
      (by linarith only [hn,hρ])
    linarith only [hn',HT.guarded_disk_margin]
  have hGuard : 128<d*(a/2) := by
    nlinarith only [HT.guarded_disk_margin,mul_nonneg hd.le hρ]
  let P : Set ℂ := {z | a/2<z.re}∩Metric.ball (0:ℂ) (Kmax+1)
  let Q : Set ℂ := {z | a/2≤z.re}∩Metric.closedBall (0:ℂ) (Kmax+1)
  have hPopen : IsOpen P := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hPhalf : Convex ℝ {z : ℂ | a/2<z.re} :=
    convex_halfSpace_gt (f:=fun z : ℂ => z.re) Complex.reCLM.toLinearMap.isLinear _
  have hPconv : Convex ℝ P := hPhalf.inter (convex_ball _ _)
  have hPQ : P⊆Q := by
    intro z hz
    have hzRe : a/2<z.re := hz.1
    refine ⟨?_,ball_subset_closedBall hz.2⟩
    change a/2≤z.re
    exact hzRe.le
  have hQclosed : IsClosed Q :=
    (isClosed_le continuous_const Complex.continuous_re).inter Metric.isClosed_closedBall
  have hQcompact : IsCompact Q :=
    (isCompact_closedBall (0:ℂ) (Kmax+1)).of_isClosed_subset hQclosed inter_subset_right
  have hQD : Q⊆physicalWeightLogDomain d := by
    intro z hz
    exact hGuard.trans_le (mul_le_mul_of_nonneg_left hz.1 hd.le)
  have hAna := weightLog_analyticOnNhd_physical_domain hd
  have hDer : ContinuousOn (deriv (weightLog d)) Q := fun z hz =>
    ((hAna z (hQD hz)).deriv.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hQcompact.exists_bound_of_continuousOn hDer
  have hKP : curvedCut b χ⊆P := by
    intro z hz
    have H := HT.cut_geometry.pointwise z hz
    refine ⟨?_,?_⟩
    · change a/2<z.re
      linarith only [ha,H.1]
    · rw [Metric.mem_ball,dist_zero_right]
      linarith only [H.2.2]
  have D : SzegoData a b Xr L C χ χ' (weightLog d) P :=
    ⟨HS.graph.height_pos,HS.graph.graph_value,HS.graph.graph_deriv,
      HS.graph.graph_deriv_cont,HS.graph.graph_cont,HS.graph.graph_deriv_bound,
      HS.graph.left_end,HS.graph.right_end,hPopen,hPconv,hKP,
      hAna.mono (hPQ.trans hQD),fun z hz => hC z (hPQ hz)⟩
  exact szegoFunction_holomorphic D

private theorem defI_gaugeInv_continuousAt {z : ℂ} (hz : z≠0) : ContinuousAt gaugeInv z := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [gaugeInv]
  all_goals first | exact tendsto_id | exact tendsto_id.inv₀ hz

/-- The inverse of the literal exterior model is continuous off
the compact physical cut; the associated direct matrix has
determinant exactly one, not merely a heuristic lower bound. -/
theorem actual_mellin_outerModelInv_continuousAt_off_cut
    {a b Xr δ Kmax d ρ M L η B G : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    {w : ℂ} (hw : w∉curvedCut b χ) :
    let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
    let D := szegoFunction a b χ (deriv χ) (weightLog d)
    ContinuousAt (physicalMellinOuterModelInv a b d χ) w ∧
      (outerModel Dinf (curvedGamma a b χ w) (D w)).det=1 := by
  intro Dinf D
  let Γ := curvedGamma a b χ
  have hD : ContinuousAt D w := ((actual_mellin_szegoFunction_analytic_off_cut hd hρ HT HS) w hw).continuousAt
  have hD₀ : D w≠0 := Complex.exp_ne_zero _
  have hDinf : Dinf≠0 := szegoInfinity_ne_zero _ _ _ _ _
  have hΓ₀ : Γ w≠0 := curvedGamma_ne_zero a b χ w
  have hΓ : ContinuousAt Γ w :=
    (curvedGamma_global_diff HS.graph.height_pos HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end (fun y hy => (HS.graph.graph_value y hy).1)
      hw).continuousAt
  have hDg : ContinuousAt (fun z => gaugeInv (D z)) w :=
    (defI_gaugeInv_continuousAt hD₀).comp hD
  have hInvΓ : ContinuousAt (fun z : ℂ => (Γ z)⁻¹) w := hΓ.inv₀ hΓ₀
  have hGauge : ContinuousAt (fun z : ℂ => gaugeInv z) ((Γ w)⁻¹) :=
    defI_gaugeInv_continuousAt (z:=((Γ w)⁻¹)) (inv_ne_zero hΓ₀)
  have hInvΓT : Tendsto (fun z : ℂ => (Γ z)⁻¹) (𝓝 w) (𝓝 ((Γ w)⁻¹)) := hInvΓ.tendsto
  have hGaugeT : Tendsto gaugeInv (𝓝 ((Γ w)⁻¹)) (𝓝 (gaugeInv ((Γ w)⁻¹))) :=
    hGauge.tendsto
  have hGg : ContinuousAt (fun z : ℂ => gaugeInv ((Γ z)⁻¹)) w :=
    hGaugeT.comp hInvΓT
  refine ⟨?_,outerModel_det _ _ _ hDinf hΓ₀ hD₀⟩
  change ContinuousAt (fun z => gaugeInv (D z)*outer0 ((Γ z)⁻¹)*gauge Dinf) w
  unfold outer0
  exact (hDg.mul ((continuousAt_const.mul hGg).mul continuousAt_const)).mul continuousAt_const

end

#print axioms Nuttall.DeficitI.actual_mellin_szegoFunction_analytic_off_cut
#print axioms Nuttall.DeficitI.actual_mellin_outerModelInv_continuousAt_off_cut

end Nuttall.DeficitI
