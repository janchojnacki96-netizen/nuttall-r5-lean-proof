import Nuttall.DeficitIActualStoppedOuterActiveLabelCutTube
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Ambient bound for the actual first-mode exterior row at nonreal
points off the original source and strictly outside both stopped disks.
The geometric label need not be locally constant. -/
theorem firstMode_stopped_H_exterior_ambient_nonreal_off_source
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (c : Fin p→ℂ)
    {a b u h R lam d ε ρ M Xr L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart stop.Q (stop.E t).chart.tip (stop.F t) (F₁ t) (F₂ t)
      (stop.E t).chart.Z (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0<ρ) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁) (hu : 0<u) (hd : 0<d)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (stop.E j).ρ<‖w-(stop.E j).chart.tip‖)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d))
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) (j : Fin 2) :
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (stop.Q.c₁/stop.Q.m) 1)*ρ) →
    Integrable (firstModeSourceDensity q p a b d ε χ c) →
    ∃ D>0, ∀ᶠ z in 𝓝 w, ‖(H z).ofLp j‖≤D := by
  intro H yL yU g hMid hg
  let Λ := max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m))
  let Raw (t : Option Bool) := firstModeLipRawRow q p a b u h R lam d ε χ c ell t
  let label := d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ
  have hDist := actual_stopped_outer_activeLabel_infDist_le stop.E stop.Q stop.F F₁ F₂ Z₁ C hρ hSmall hAxis hMid
  have hN : ∀ u : Bool, ∀ᶠ z in 𝓝 w, (stop.E u).ρ<‖z-(stop.E u).chart.tip‖ := by
    intro u
    exact ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk u))
  have hOuter : H =ᶠ[𝓝 w] (fun z => Raw (label z) z) := by
    filter_upwards [hN false,hN true] with z h0 h1
    have hD (u : Bool) : (stop.E u).ρ≤‖z-(stop.E u).chart.tip‖ := by
      cases u
      · exact h0.le
      · exact h1.le
    exact firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hD
  have hNone : AnalyticAt ℂ (fun z => (Raw none z).ofLp j) w :=
    firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam)
      HS hd hu c ell none hg hSource hIm (Or.inl rfl) j
  have hPoint (t : Option Bool) (hCont : ContinuousAt (fun z => (Raw t z).ofLp j) w) :
      ∀ᶠ z in 𝓝 w, ‖(Raw t z).ofLp j‖≤‖(Raw t w).ofLp j‖+1 :=
    (hCont.norm.tendsto.eventually (Iio_mem_nhds (by linarith))).mono (fun _ hz => le_of_lt hz)
  by_cases hU : w∈physicalCutTube (curvedCut b χ) (M*ρ)
  · have hA (t : Option Bool) : AnalyticAt ℂ (fun z => (Raw t z).ofLp j) w :=
      firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam)
        HS hd hu c ell t hg hSource hIm (Or.inr (hTube hU)) j
    let D := max (‖(Raw none w).ofLp j‖+1)
      (max (‖(Raw (some false) w).ofLp j‖+1) (‖(Raw (some true) w).ofLp j‖+1))
    have hPos : 0 < D := (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one).trans_le
      (le_max_left _ _)
    refine ⟨D,hPos,?_⟩
    filter_upwards [hOuter,hPoint none hNone.continuousAt,
      hPoint (some false) (hA _).continuousAt,hPoint (some true) (hA _).continuousAt]
      with z hz h0 h1 h2
    rw [hz]
    cases hTag : label z with
    | none => exact h0.trans (le_max_left _ _)
    | some t =>
      cases t
      · exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hFar : Λ*ρ < infDist w (curvedCut b χ) := by
      change ¬ infDist w (curvedCut b χ) < M*ρ at hU
      exact (mul_lt_mul_of_pos_right hM hρ).trans_le (le_of_not_gt hU)
    have hInf : ContinuousAt (fun z : ℂ => infDist z (curvedCut b χ)) w :=
      (Metric.continuous_infDist_pt (curvedCut b χ)).continuousAt
    have hF : ∀ᶠ z in 𝓝 w, Λ*ρ < infDist z (curvedCut b χ) :=
      hInf.tendsto.eventually (Ioi_mem_nhds hFar)
    refine ⟨‖(Raw none w).ofLp j‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
    filter_upwards [hOuter,hF,hPoint none hNone.continuousAt] with z hz hf hB
    have hEmpty : label z=none := by
      by_contra hAct
      exact (not_le_of_gt hf) (hDist z hAct)
    rw [hz,hEmpty]
    exact hB


end
end Nuttall.DeficitII
