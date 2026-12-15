import Nuttall.DeficitIIFirstModeUpperObliqueSeed
import Nuttall.DeficitIActualLowerObliqueCollarHeightSeed

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric Filter PhaseGraphSlope AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- All four exact signed oblique height anchors follow from the
upper nonbalance and reflection of the same inverse charts. -/
theorem firstMode_signed_oblique_anchors_of_angle_gap
    (E : Bool → CauchyLensEndpointAssemblyData)
    {b u h R ε : ℝ} {B κ : ℂ}
    (hb : 0 < b) (hER : ∀ tip, 0 < (E tip).chart.R)
    (hB : B^2=(2:ℂ)*I*(b:ℂ)) (hBr : 0 < B.re)
    (hκ : Complex.exp (-κ) = -1)
    (hG : 0 < (B * phaseM u h R ε (E true).chart.tip).re)
    (hAngle : (phaseM u h R ε (E true).chart.tip).re ≠ -(phaseM u h R ε (E true).chart.tip).im)
    (hAnalytic : AnalyticAt ℂ (fun ξ => phaseM u h R ε ((E true).chart.tip+ξ)) 0)
    (hInv : let A := (E true).chart.tip
      let H := endpointH (2*I*(b:ℂ)) B (fun ξ => phaseM u h R ε (A+ξ))
      ∀ᶠ z in 𝓝 (0:ℂ), chartL H κ ((E true).chart.Z z-A)=z)
    (hReflection : ∀ᶠ z in 𝓝 (0:ℂ), (E false).chart.Z z = conj ((E true).chart.Z (conj z))) :
    ∀ tip k : Bool, ∃ t : ℝ, t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im≠0 := by
  have hU (s : Bool) : ((E true).chart.velocity s 0).im ≠ 0 :=
    firstMode_upper_oblique_seed_zero_of_angle_gap (E true) s hb (hER true)
      hB hBr hκ hG hAngle hAnalytic hInv
  have hZero : (0:ℝ) ∈ Ioo (-(E true).chart.R) (E true).chart.R :=
    ⟨neg_lt_zero.mpr (hER true),hER true⟩
  intro tip k
  cases tip
  · have hs : ((E false).collar k).side = !(((E true).collar (!k)).side) := by
      simp [(E false).side,(E true).side]
    have hSmall (r : ℝ) (hr : 0 < r) :
        ∃ t : ℝ, t∈Ioo (-(E true).chart.R) (E true).chart.R ∧ |t|<r ∧
          ((E true).chart.velocity ((E true).collar (!k)).side t).im ≠ 0 := by
      exact ⟨0,hZero,by simpa only [abs_zero] using hr,by simpa only [(E true).side] using hU (!k)⟩
    simpa only [(E false).side] using actual_lower_oblique_collar_height_seed_of_reflection
      (E true) (E false) (!k) k (hER true) (hER false) hs hReflection hSmall
  · exact ⟨0,hZero,hU k⟩

end
end Nuttall.DeficitII
