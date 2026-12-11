import Nuttall.DeficitIPhysicalUpperVerticalRadialGrowth
import Nuttall.DeficitIPhysicalTipVerticalModelAngle
import Nuttall.DeficitILowerEndpointGraph

/-! The true upward vertical's local plus and minus sides in the same
physical inverse chart. Increasing model angle moves to the west,
hence to the oriented plus bank. Both sides stay strictly in the
same lower-right model sector. This is a local statement. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Topology
noncomputable section

theorem physical_upper_vertical_west_plus_east_minus
    {a b u h R ε r s dlo dhi K : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (hε : 0 ≤ ε) (hr : 0 < r) (hs : 0 < s) :
    let A := cartPoint a b
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1)
      (fun ξ => phaseM u h R ε (A+ξ))
    let L := chartL H ((Real.pi:ℂ)*I)
    AnalyticAt ℂ L 0 → deriv L 0 ≠ 0 →
    ∀ D : PhysicalEndpointInverseCertificate A L r s dlo dhi K,
      ∀ᶠ t in 𝓝[>] (0:ℝ),
      let w₀ := cartPoint a (b+t)
      let l := L (I*(t:ℂ))
      let z := fun θ : ℝ => l*Complex.exp ((θ:ℂ)*I)
      D.Z l = w₀ ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ θ : ℝ, θ ∈ Ioo (-δ) δ → z θ ∈ ball (0:ℂ) s ∧
          0 < (z θ).re ∧ (z θ).im < 0 ∧ L (D.Z (z θ)-A) = z θ) ∧
        (∀ θ : ℝ, θ ∈ Ioo 0 δ → (D.Z (z θ)).re < a ∧
          0 < sideDet I (D.Z (z θ)-w₀)) ∧
        (∀ θ : ℝ, θ ∈ Ioo (-δ) 0 → a < (D.Z (z θ)).re ∧
          sideDet I (D.Z (z θ)-w₀) < 0) := by
  intro A H L hAnal hNonzero D
  have hRad := physical_upper_vertical_radial_growth hr hs hAnal hNonzero D
  obtain ⟨T,hT,hAngle⟩ := physical_upper_chart_vertical_below_auxiliary ha hb hu hh hR hε
  have hShort : ∀ᶠ t in 𝓝[>] (0:ℝ), t < T :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hT)
  filter_upwards [self_mem_nhdsWithin, hRad, hShort] with t ht hRt htT
  intro w₀ l z
  have hAeq : endpointPoint a b 1 = A := by
    apply Complex.ext <;> simp [A,endpointPoint]
  have hAngleT : 0 < l.re ∧ l.im < 0 := by
    simpa only [hAeq] using hAngle t ⟨ht,htT⟩
  obtain ⟨hl,hZraw,hGrow,_⟩ := hRt
  have hZ : D.Z l = w₀ := hZraw
  have hVert : (D.Z l).re = a := by rw [hZ]; exact cartPoint_re a (b+t)
  obtain ⟨d₁,hd₁,hWest,hEast⟩ :=
    physicalTip_inverse_angular_sides D (ball_subset_closedBall hl) hVert hGrow
  have hz0 : z 0 = l := by simp [z]
  have hzC : Continuous z := by unfold z; fun_prop
  have hzLim : Tendsto z (𝓝 (0:ℝ)) (𝓝 l) := by
    rw [← hz0]
    exact hzC.continuousAt
  have hrlim : Tendsto Complex.re (𝓝 l) (𝓝 l.re) := Complex.continuous_re.continuousAt
  have hilim : Tendsto Complex.im (𝓝 l) (𝓝 l.im) := Complex.continuous_im.continuousAt
  have hBall : ∀ᶠ θ in 𝓝 (0:ℝ), z θ ∈ ball (0:ℂ) s :=
    hzLim.eventually (isOpen_ball.mem_nhds hl)
  have hPos : ∀ᶠ θ in 𝓝 (0:ℝ), 0 < (z θ).re :=
    (hrlim.comp hzLim).eventually (Ioi_mem_nhds hAngleT.1)
  have hNeg : ∀ᶠ θ in 𝓝 (0:ℝ), (z θ).im < 0 :=
    (hilim.comp hzLim).eventually (Iio_mem_nhds hAngleT.2)
  obtain ⟨d₀,hd₀,hNear⟩ := Metric.eventually_nhds_iff_ball.mp (hBall.and (hPos.and hNeg))
  let δ := min d₀ d₁
  have hSide (θ : ℝ) : sideDet I (D.Z (z θ)-w₀) = a-(D.Z (z θ)).re := by
    simp [sideDet,Complex.sub_re,w₀] <;> ring
  refine ⟨hZ,δ,lt_min hd₀ hd₁,?_,?_,?_⟩
  · intro θ hθ
    have hθB : θ ∈ ball (0:ℝ) d₀ := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact (abs_lt.mpr hθ).trans_le (min_le_left _ _)
    obtain ⟨hbZ,hpZ,hnZ⟩ := hNear θ hθB
    exact ⟨hbZ,hpZ,hnZ,(D.right (z θ) (ball_subset_closedBall hbZ)).2⟩
  · intro θ hθ
    have h := hWest θ ⟨hθ.1,hθ.2.trans_le (min_le_right _ _)⟩
    exact ⟨h,by rw [hSide]; exact sub_pos.mpr h⟩
  · intro θ hθ
    have hd : -d₁ ≤ -δ := neg_le_neg (min_le_right _ _)
    have h := hEast θ ⟨hd.trans_lt hθ.1,hθ.2⟩
    exact ⟨h,by rw [hSide]; exact sub_neg.mpr h⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_west_plus_east_minus
