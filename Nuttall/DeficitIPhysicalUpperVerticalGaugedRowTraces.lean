import Nuttall.DeficitIPhysicalY2RegularVerticalTraces
import Nuttall.DeficitIPhysicalUpperVerticalMellinGauge
import Nuttall.DeficitIPhysicalUpperRegularGContinuity

/-! Ordinary traces of the actual diagonally gauged homogeneous row U.
The upper shear appears here as the exact outgoing vertical jump,
distinct from the lower triangular lens transform S. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative
open scoped Topology
noncomputable section

theorem physical_upper_vertical_gauged_row_extensions
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t η δ : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (hHeight : b < b+t-η)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let w₀ := cartPoint a (b+t)
    let T := curvedRoot a b χ
    let G := fun w => localG u h R lam eps w (rootSheet a u w (T w))
    let ell := upperVerticalGConstant a u h R lam eps
    let g := fun w => (q:ℂ)*(G w-ell/2)
    let C := Complex.exp (weightLog d w₀)*
      Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w₀ (T w₀))
    let U₁ := fun w => physicalHomogeneousY c₀ a b χ q τ d w 0*Complex.exp (-g w)
    let U₂ := fun w => physicalHomogeneousY c₀ a b χ q τ d w 1*Complex.exp (g w)
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ContinuousAt U₁ w₀ ∧
    ∃ Uplus Uminus : ℂ → ℂ,
      ContinuousAt Uplus w₀ ∧ ContinuousAt Uminus w₀ ∧
      U₂ =ᶠ[𝓝[{z : ℂ | z.re < a}] w₀] Uplus ∧
      U₂ =ᶠ[𝓝[{z : ℂ | a < z.re}] w₀] Uminus ∧
      Uplus w₀=Uminus w₀+U₁ w₀*C := by
  intro X eps d P ω w₀ T G ell g C U₁ U₂ hR hClear hg
  let W := {z : ℂ | z.re < a}
  let E := {z : ℂ | a < z.re}
  have hG : ContinuousAt G w₀ :=
    physical_upper_regular_G_continuous hb hu ht ha hb₂ hχ hendL hendR hRight
  have hgC : ContinuousAt g w₀ :=
    continuousAt_const.mul (hG.sub continuousAt_const)
  have hExp : ContinuousAt (fun w => Complex.exp (g w)) w₀ :=
    Complex.continuous_exp.continuousAt.comp hgC
  have hNeg : ContinuousAt (fun w => Complex.exp (-g w)) w₀ :=
    Complex.continuous_exp.continuousAt.comp hgC.neg
  have hPoly : ContinuousAt (fun w => P.eval w) w₀ := P.continuous.continuousAt
  have hC₁ : ContinuousAt U₁ w₀ := by
    change ContinuousAt (fun w => physicalHomogeneousY c₀ a b χ q τ d w 0*
      Complex.exp (-g w)) w₀
    simp_rw [physicalHomogeneousY_first]
    exact hPoly.mul hNeg
  obtain ⟨Yp,Ym,hYp,hYm,hEqp,hEqm,hDif⟩ :=
    physicalY2_regular_upper_vertical_extensions c₀ hq τ hX hb hχ ⟨hendL,hendR⟩
      hη hδ hHeight hClear hg
  have hD₀ : 128 ≤ d*w₀.re := by
    change 128 ≤ d*(cartPoint a (b+t)).re
    rw [cartPoint_re]
    exact hClear.le
  have hGauge : ω w₀*Complex.exp (g w₀+g w₀)=C := by
    rw [show g w₀+g w₀ = 2*(q:ℂ)*(G w₀-ell/2) by unfold g; ring]
    exact upperVertical_scaledMellin_curved_gauge_coefficient hq τ hX
      hu hh hb ht ha hb₂ hχ hendL hendR hRight hR hD₀
  refine ⟨hC₁,(fun w => Yp w*Complex.exp (g w)),(fun w => Ym w*Complex.exp (g w)),
    hYp.mul hExp,hYm.mul hExp,?_,?_,?_⟩
  · exact hEqp.mono fun w hw => congrArg (fun v : ℂ => v*Complex.exp (g w)) hw
  · exact hEqm.mono fun w hw => congrArg (fun v : ℂ => v*Complex.exp (g w)) hw
  · have h₁ : U₁ w₀=P.eval w₀*Complex.exp (-g w₀) := by
      change physicalHomogeneousY c₀ a b χ q τ d w₀ 0 * Complex.exp (-g w₀) = _
      rw [physicalHomogeneousY_first]
    rw [h₁,← hGauge]
    calc
      Yp w₀*Complex.exp (g w₀) =
          Ym w₀*Complex.exp (g w₀)+(Yp w₀-Ym w₀)*Complex.exp (g w₀) := by ring
      _ = _ := by
        rw [hDif]
        have hExpId : Complex.exp (-g w₀)*Complex.exp (g w₀+g w₀) =
            Complex.exp (g w₀) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        linear_combination -(P.eval w₀*ω w₀)*hExpId

theorem physical_upper_vertical_gauged_row_traces
    {n q : ℕ} (c₀ : Fin n → ℂ) (hq : 0 < q) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam t η δ : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (hη : 0 < η) (hδ : 0 < δ) (hHeight : b < b+t-η)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hendL : χ (-b) = a) (hendR : χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    let P := kernelPolynomial c₀
    let ω := scaledMellinWeight q τ d
    let w₀ := cartPoint a (b+t)
    let T := curvedRoot a b χ
    let G := fun w => localG u h R lam eps w (rootSheet a u w (T w))
    let ell := upperVerticalGConstant a u h R lam eps
    let g := fun w => (q:ℂ)*(G w-ell/2)
    let C := Complex.exp (weightLog d w₀)*
      Complex.exp ((q:ℂ)*phaseWithRoot a u h R lam eps w₀ (T w₀))
    let U₁ := fun w => physicalHomogeneousY c₀ a b χ q τ d w 0*Complex.exp (-g w)
    let U₂ := fun w => physicalHomogeneousY c₀ a b χ q τ d w 1*Complex.exp (g w)
    2/R = 1+eps*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 < d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) P ω) →
    ContinuousAt U₁ w₀ ∧
    ∃ Uplus Uminus : ℂ,
      Tendsto U₂ (𝓝[{z : ℂ | z.re < a}] w₀) (𝓝 Uplus) ∧
      Tendsto U₂ (𝓝[{z : ℂ | a < z.re}] w₀) (𝓝 Uminus) ∧
      Uplus=Uminus+U₁ w₀*C := by
  intro X eps d P ω w₀ T G ell g C U₁ U₂ hR hClear hg
  obtain ⟨hC₁,Up,Um,hUp,hUm,hEqp,hEqm,hDif⟩ :=
    physical_upper_vertical_gauged_row_extensions c₀ hq τ hX hu hh hb ht
      hη hδ hHeight ha hb₂ hχ hendL hendR hRight hR hClear hg
  have hTp : Tendsto Up (𝓝 w₀) (𝓝 (Up w₀)) := hUp
  have hTm : Tendsto Um (𝓝 w₀) (𝓝 (Um w₀)) := hUm
  exact ⟨hC₁,Up w₀,Um w₀,(hTp.mono_left nhdsWithin_le_nhds).congr' hEqp.symm,
    (hTm.mono_left nhdsWithin_le_nhds).congr' hEqm.symm,hDif⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_gauged_row_traces
#print axioms Nuttall.DeficitI.physical_upper_vertical_gauged_row_extensions
