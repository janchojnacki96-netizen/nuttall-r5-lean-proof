import Nuttall.DeficitICauchyActualStoppedHExteriorRays
import Nuttall.DeficitIIFirstModeExteriorRayAmbient

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot LensCommonCollar
open SzegoLocalTubeBound LowerEndpointGraph HomogeneousRow PhysicalPhaseAdapter TruncatedDeformation OuterLog
open scoped Topology
noncomputable section

set_option maxHeartbeats 2200000 in
/-- The selected physical exterior rays have the local raw-none selector,
so the ordinary first-mode bank estimates bound the actual stopped row. -/
theorem firstMode_stopped_H_ambient_on_physical_outRay
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {q p : ℕ} (coef : Fin p → ℂ)
    {a b u h R lam d ε Xr ρ L η B G s : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} (tip : Bool)
    (C : Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (stop.E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hTip : ∀ j, (stop.E j).chart.tip = cartPoint a (LensHorizontalOverlap.sideSign j*b))
    (hRho : ∀ j, (stop.E j).ρ = ρ)
    (hO : (stop.E tip).o = if tip then I else -I)
    (hr : ρ ∈ Ioc 0 stop.Q.ρmax) (hs : 0 < s)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*ρ) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*ρ ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)
    (hu : 0 < u) (hd : 0 < d)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ coef))
    (ell : ℂ) (j : Fin 2) :
    let v := (stop.E tip).outRay s
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell
    ∃ C ≥ 0, ∀ᶠ z in 𝓝 v, z ∉ range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖ ≤ C := by
  intro v H
  have hb := HS.graph.height_pos
  have hB (i : Bool) : (stop.E i).chart.tip.im = LensHorizontalOverlap.sideSign i*b := by
    rw [hTip i,cartPoint_im]
  obtain ⟨hV,hAt,hDisk⟩ :=
    d8ActualStoppedOutRay_physical_admission stop.E stop.Q stop.F F₁ F₂ Z₁ tip
      C hRho hB hO hr.1 hb hs
  have hTag := d8ActualStoppedOuterLensLabel_eventually_none_outRay stop.E stop.Q stop.F
    F₁ F₂ Z₁ tip (s := s) C hr hSmall hPad hWidth hOrder (add_pos hr.1 hs) χ hV hAt
  have hD (i : Bool) : ∀ᶠ z in 𝓝 v, (stop.E i).ρ < ‖z-(stop.E i).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk i))
  have hLiteral : H =ᶠ[𝓝 v] firstModeLipRawRow q p a b u h R lam d ε χ coef ell none := by
    filter_upwards [hTag,hD false,hD true] with z hz h0 h1
    have hDz (i : Bool) : (stop.E i).ρ ≤ ‖z-(stop.E i).chart.tip‖ := by
      cases i
      · exact h0.le
      · exact h1.le
    change firstModeStoppedH stop q p a b u h R lam d ε ρ χ coef ell z = _
    rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ coef ell hDz,hz]
  have hRe : v.re = a := by
    have h := congrArg Complex.re hV
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      zero_mul,mul_zero,sub_zero] at h
    rw [hTip tip,cartPoint_re] at h
    linarith only [h]
  have hIm : v.im = LensHorizontalOverlap.sideSign tip*b +
        LensHorizontalOverlap.sideSign tip*(ρ+s) := by
    have h := congrArg Complex.im hV
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,mul_one,add_zero] at h
    rw [hB tip] at h
    linarith only [h]
  have hy : b < v.im ∨ v.im < -b := by
    cases tip
    · right
      simp only [LensHorizontalOverlap.sideSign] at hIm
      linarith only [hIm, hr.1, hs]
    · left
      simp only [LensHorizontalOverlap.sideSign] at hIm
      linarith only [hIm, hr.1, hs]
  have hv : cartPoint a v.im = v := by
    apply Complex.ext
    · rw [cartPoint_re,hRe]
    · exact cartPoint_im _ _
  have hLit' : H =ᶠ[𝓝 (cartPoint a v.im)]
      firstModeLipRawRow q p a b u h R lam d ε χ coef ell none := by
    rw [hv]
    exact hLiteral
  have hs' := firstMode_stopped_H_ambient_at_regular_exterior_ray stop
    (h:=h) (R:=R) (lam:=lam) (ε:=ε) (ρ:=ρ) coef hu hd HS hy ell j hI hLit'
  rw [hv] at hs'
  exact hs'

end
end Nuttall.DeficitII
