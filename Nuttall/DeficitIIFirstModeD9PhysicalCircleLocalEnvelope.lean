import Nuttall.DeficitIIFirstModeD9CircleFixedLensCaps
import Nuttall.DeficitIIFirstModeD9CirclePhysicalFactorGuards
import Nuttall.DeficitIIFirstModeD9CircleHilbertRowEnvelope
import Nuttall.DeficitIIFirstModeRegularDiskActualInverseCaps

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open Airy Airy.Saddle OuterReflection
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- At every point of the exact small endpoint circle, one ambient
envelope bounds the actual stopped Hilbert row off the original source.
The two inverses and the three possible lens labels use the same
geometry and the same weight. -/
theorem firstMode_stopped_H_local_envelope_on_actual_circle
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ M Xr L η B K : ℝ} {χ χ₂ : ℝ → ℝ} {W : Set ℂ}
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (DC : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ (G.E true).chart.Z Z₁ 1)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hq : 0<q) (hu : 0<u) (hd : 0<d)
    (hρ : 0<ρ) (hr : ρ<b) (hM : 1<M)
    (hρR : ρ ≤ G.Q.R) (hρS : G.Q.U*ρ ≤ G.Q.S)
    (hTip : ∀ t, (G.E t).chart.tip=cartPoint a (if t then b else -b))
    (hRad : ∀ t, (G.E t).ρ=ρ)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDX : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool) {w₀ : ℂ} (hw : ‖w₀-(G.E tip).chart.tip‖=ρ) :
    ∃ B ≥ 0, ∀ᶠ z in 𝓝 w₀, z∉range (physicalMomentPoint a b χ) →
      ‖firstModeStoppedH G q p a b u h R lam d ε ρ χ c ell z‖ ≤ B := by
  obtain ⟨hDom,hRef,hOther⟩ :=
    firstMode_circle_local_caps_physical_guards G HS hρ hr hM hTip hRad tip hw
  have hw' : ‖w₀-cartPoint a (if tip then b else -b)‖=ρ := by
    simpa only [hTip tip] using hw
  have hSph : w₀∈Metric.sphere (cartPoint a (if tip then b else -b)) ρ := by
    simpa only [Metric.mem_sphere,dist_eq_norm] using hw'
  obtain ⟨_,hA,hB⟩ := firstMode_small_endpoint_sphere_slit_and_nontip tip hρ hr hSph
  have hIm : w₀.im≠0 := by
    have hh := Complex.abs_im_le_norm (w₀-cartPoint a (if tip then b else -b))
    rw [Complex.sub_im,cartPoint_im,hw'] at hh
    intro he
    rw [he,zero_sub,abs_neg] at hh
    cases tip <;> simp only [Bool.false_eq_true,if_false,if_true,abs_neg,abs_of_pos (hρ.trans hr)] at hh <;>
      linarith only [hh,hr]
  have hw'' : ‖w₀-cartPoint a (if !(!tip) then b else -b)‖=ρ := by
    simpa only [Bool.not_not] using hw'
  obtain ⟨A,hAn,hArow⟩ := firstMode_fixed_lens_rows_local_caps_of_physical_Y2 c ell
    (hρ.trans hr) hu hd HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩
      (fun y hy => (HS.graph.graph_value y hy).1) hDX hDC hD₂ hI hDom hIm hA hB
  obtain ⟨Bp,Bn,hInv⟩ := firstMode_regular_disk_actual_inverse_caps
    (h:=h) (R:=R) (lam:=lam) (ε:=ε) hq G.Q DC (!tip)
    hρ le_rfl hr hM hρR hρS HS hEven hw'' hRef hu hd hIm hA hB
  apply firstMode_stopped_circle_norm_envelope_of_local_factor_caps
    G q p a b u h R lam d ε ρ χ c ell tip w₀ hOther
  · intro tag
    exact ⟨A,hAn,hArow.mono (fun _ hz hw => hz hw tag)⟩
  · let D := max 0 (max Bp Bn)
    refine ⟨D,le_max_left _ _,?_⟩
    filter_upwards [hInv] with z hz hzOff
    have hg := hz hzOff
    have hp : ‖(if tip then firstModeUpperCircleValue q ρ a b d χ (G.F true)
          (fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)) z
        else lowerParametrixReflection (firstModeUpperCircleValue q ρ a b d χ (G.F true)
          (fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))) z)⁻¹‖ ≤ Bp := by
      cases tip <;> simpa only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] using hg.1
    exact ⟨hp.trans ((le_max_left Bp Bn).trans (le_max_right _ _)),
      hg.2.trans ((le_max_right Bp Bn).trans (le_max_right _ _))⟩

end
end Nuttall.DeficitII
