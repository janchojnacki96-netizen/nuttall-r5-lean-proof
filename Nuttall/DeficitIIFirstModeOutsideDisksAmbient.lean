import Nuttall.DeficitIActualOriginalSourceOutsideDisksClassifier
import Nuttall.DeficitIIFirstModePhysicalExteriorRayAmbient
import Nuttall.DeficitIIFirstModeExteriorAmbientUniformLabels
import Nuttall.DeficitIIFirstModeOldKAmbientFromBanks

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory Metric CurvedRoot LensCommonCollar
open SzegoLocalTubeBound LowerEndpointGraph HomogeneousRow PhysicalPhaseAdapter
open TruncatedDeformation OuterLog PhysicalCutClearance CurvedQuarterRoot
open scoped Topology
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Outside both closed disks the same local bound follows in the three
exact geometric cases: outside the initial contour, on its old cut,
or on either outward ray. The old-cut input is the ordinary common
bank value of the actual row, not a local majorant. -/
theorem firstMode_stopped_H_ambient_outside_both_disks
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {q p : ℕ} (c : Fin p → ℂ)
    {a b u h R lam d ε ρ M Xr L η B G : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart stop.Q (stop.E t).chart.tip (stop.F t) (F₁ t) (F₂ t)
      (stop.E t).chart.Z (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hTip : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (stop.E t).ρ = ρ)
    (hOut : ∀ t : Bool, (stop.E t).o = if t then I else -I)
    (hr : ρ ∈ Ioc 0 stop.Q.ρmax) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hu : 0 < u) (hd : 0 < d)
    (hM : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S →
      (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hDisk : ∀ j, (stop.E j).ρ < ‖w-(stop.E j).chart.tip‖)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hTube : MapsTo id (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d))
    (hIm : w.im ≠ 0) (ell : ℂ) (j : Fin 2) :
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    (∀ y ∈ Icc yL yU, y ∈ Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y| ≤ (max (stop.Q.c₁/stop.Q.m) 1)*ρ) →
    Integrable (firstModeSourceDensity q p a b d ε χ c) →
    (∀ y ∈ Ioo (-b) b, w = cartPoint (χ y) y →
      ∃ v : Fin 2 → ℂ,
        Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] (cartPoint (χ y) y)) (𝓝 v) ∧
        Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] (cartPoint (χ y) y)) (𝓝 v)) →
    ∃ K ≥ 0, ∀ᶠ z in 𝓝 w, z ∉ range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖ ≤ K := by
  intro H yL yU g hMid hI hBanks
  by_cases ho : w ∈ range (physicalMomentPoint a b χ)
  · have hb := HS.graph.height_pos
    have hEnds := And.intro HS.graph.left_end HS.graph.right_end
    rcases actual_original_source_outside_disks_cut_or_open_native_ray
      stop.E hb hr.1 hEnds hTip hRadius hOut hDisk ho with ⟨y,hy,hw⟩ | ⟨tip,s,hs,hw⟩
    · have hK := firstMode_stopped_H_oldK_ambient_of_same_banks stop
        (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) (ρ:=ρ) c ell hy
        (HS.graph.graph_value y hy).1 hEnds j (hBanks y hy hw)
      rw [hw]
      exact hK
    · have hTS (t : Bool) : (stop.E t).chart.tip =
          cartPoint a (LensHorizontalOverlap.sideSign t*b) := by
        cases t
        · have h' := hTip false
          norm_num [LensHorizontalOverlap.sideSign] at h' ⊢
          exact h'
        · have h' := hTip true
          norm_num [LensHorizontalOverlap.sideSign] at h' ⊢
          exact h'
      have hA := firstMode_stopped_H_ambient_on_physical_outRay stop F₁ F₂ Z₁
        (h:=h) (R:=R) (lam:=lam) (ε:=ε) c tip (C tip) hTS hRadius (hOut tip)
        hr hs hSmall hPad hWidth hOrder hu hd HS hI ell j
      rw [hw]
      exact hA
  · obtain ⟨K,hK,hB⟩ := firstMode_stopped_H_exterior_ambient_nonreal_off_source
      stop F₁ F₂ Z₁ (h:=h) (R:=R) (lam:=lam) (ε:=ε) c C hr.1 hSmall hu hd hM hAxis
      hDisk HS hTube ho hIm ell j hMid hI
    exact ⟨K,hK.le,hB.mono fun _ hz _ => hz⟩

end
end Nuttall.DeficitII
