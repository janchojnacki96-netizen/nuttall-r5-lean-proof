import Nuttall.DeficitIIFirstModeSignedObliqueAnchors
import Nuttall.DeficitIIFirstModeUpperMultiplierAngleGap

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter PhaseGraphSlope EndpointPositivity AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- At the signed saddle the scalar hypotheses for all four seeds
are supplied by A19 and the exact angle estimate. Only the identity
of the upper inverse and its lower reflection remain geometric inputs. -/
theorem firstMode_signed_oblique_anchors_of_saddle
    {e lam : ℝ} (S : TempoA16Saddle e lam)
    (E : Bool → CauchyLensEndpointAssemblyData)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hER : ∀ tip, 0 < (E tip).chart.R)
    (hTip : (E true).chart.tip = endpointPoint S.a S.b 1)
    {κ : ℂ} (hκ : Complex.exp (-κ) = -1)
    (hInv : let A := (E true).chart.tip
      let H := endpointH (2*I*(S.b:ℂ)) (endpointFactor S.b 1)
        (fun ξ => phaseM S.u S.h S.R e (A+ξ))
      ∀ᶠ z in 𝓝 (0:ℂ), chartL H κ ((E true).chart.Z z-A)=z)
    (hReflection : ∀ᶠ z in 𝓝 (0:ℂ),
      (E false).chart.Z z = conj ((E true).chart.Z (conj z))) :
    ∀ tip k : Bool, ∃ t : ℝ, t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im≠0 := by
  let B := endpointFactor S.b 1
  have he1 : e ≤ 1 := by linarith only [heSmall]
  obtain ⟨hAnalytic,_,_,_,hPos⟩ :=
    a19_signed_endpoint_input S he he1 hbudget (Or.inl (rfl : (1:ℝ)=1))
  have hB : B^2=(2:ℂ)*I*(S.b:ℂ) := by
    apply Complex.ext <;>
      simp [B,endpointFactor,pow_two,Complex.mul_re,Complex.mul_im,Real.mul_self_sqrt S.b_pos.le] <;> ring
  have hBr : 0 < B.re := by
    simpa [B,endpointFactor] using Real.sqrt_pos.2 S.b_pos
  have hG : 0 < (B * phaseM S.u S.h S.R e (E true).chart.tip).re := by
    rw [hTip]
    exact (by norm_num : (0:ℝ)<2/27).trans_le
      (by simpa only [B,endpointH,rootFactor_zero,add_zero] using hPos)
  have hAngle : (phaseM S.u S.h S.R e (E true).chart.tip).re ≠
      -(phaseM S.u S.h S.R e (E true).chart.tip).im := by
    rw [hTip]
    exact (firstMode_upper_multiplier_angle_gap S he heSmall hbudget).ne
  have hAnalytic0 : AnalyticAt ℂ (fun ξ => phaseM S.u S.h S.R e ((E true).chart.tip+ξ)) 0 := by
    rw [hTip]
    exact hAnalytic 0 (Metric.mem_ball_self (by norm_num))
  exact firstMode_signed_oblique_anchors_of_angle_gap E S.b_pos hER hB hBr hκ
    hG hAngle hAnalytic0 hInv hReflection

end
end Nuttall.DeficitII
