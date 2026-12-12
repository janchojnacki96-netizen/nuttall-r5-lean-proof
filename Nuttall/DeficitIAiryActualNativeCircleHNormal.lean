import Nuttall.DeficitINativeCirclePhysicalNormal
import Nuttall.DeficitIAiryActualCircleHRadialTrace
import Nuttall.DeficitIAiryActualSelectedCircleP
import Nuttall.DeficitIAiryActualLowerCirclePReflection
import Nuttall.DeficitIMellinActualSelectedCircleS
import Nuttall.DeficitIAiryCircleHRadialIdentification
import Nuttall.DeficitIAiryCircleCommonRowOrientation

/-! Pull the verified ordinary whole-side H traces back to
the literal native arclength normal at any regular physical
circle point. No trace at excluded nodes is inferred. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1200000 in

/-- Exact normal traces in the native Fin 24 D8 chart, and the
same bank limits on any smaller physical one-sided sector.
The signed jump uses the verified plus/minus orientation. -/
theorem actual_d7_circle_H_native_normal_and_sector
    {n p : ℕ} {a b u h R lam ε d ρ κ c₀ K W M Xr δ Kmax L : ℝ}
    {χ : ℝ→ℝ} {chartUpper chartLower : ℂ→ℂ}
    (c : Fin p→ℂ) (ell : ℂ) (lower : Bool)
    (T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M)
    (B : D7CircleBudget (n:ℝ) ρ κ ε c₀ K W M)
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) (s orientation : ℝ)
    (hOri : orientation=1 ∨ orientation= -1)
    (hTip : E.chart.tip=d8CircleCenter a b (!lower))
    (hAxis : E.o=d8CircleRadial (!lower)) (hER : E.ρ=ρ)
    (hd : 0<d) (hρ : 0<ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a)) :
    let θ := cauchyLensCircleCut E.α E.β i.val+s/ρ
    let v := if lower then cauchyD8LowerCircle a b ρ θ else cauchyD8UpperCircle a b ρ θ
    let w := if lower then conj v else v
    let A := cartPoint a (if lower then -b else b)
    let chart := if lower then chartLower else chartUpper
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let Pupper := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
    let P := if lower then lowerParametrixReflection Pupper else Pupper
    let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let S := fun z : ℂ =>
      physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
        n p a b u h R lam d ε χ c ell z
    let H := fun z : ℂ => if ‖z-A‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let inRow := S v ᵥ* (P v)⁻¹
    let outRow := S v ᵥ* (N v)⁻¹
    let bank (τ : ℝ) := if orientation*τ=1 then inRow else outRow
    T.Nu=actualD7OuterUnit a b d χ (deriv χ) w →
    T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) →
    d7CircleUpper T=Pupper w →
    T.Pl=lowerParametrixReflection Pupper (conj w) →
    v∉curvedCut b χ →
    ContinuousAt Pupper w → ContinuousAt S v →
    (∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun hN : ℝ => H
        (E.point (.inl i) s + (((orientation*τ)*hN:ℝ):ℂ)*Complex.I*E.velocity (.inl i) s))
        (𝓝[>] (0:ℝ)) (𝓝 (bank τ))) ∧
    (∀ U : Set ℂ, U⊆{z | ‖z-A‖<ρ} → Tendsto H (𝓝[U] v) (𝓝 inRow)) ∧
    (∀ U : Set ℂ, U⊆{z | ρ<‖z-A‖} → Tendsto H (𝓝[U] v) (𝓝 outRow)) ∧
    bank 1=bank (-1) ᵥ* d7CircleJump T lower (decide (orientation=1)) := by
  classical
  intro θ v w A chart φ Pupper P N S H inRow outRow bank hNu hNl hPu hPl hOff hPupper hS
  have hCenter : E.chart.tip=A := by
    rw [hTip]
    cases lower <;> apply Complex.ext <;> simp [A,d8CircleCenter,cauchyD8CircleCenter]
  have hPt : E.point (.inl i) s=v := by
    have H' := E.cellPoint_eq_D8_circle_at_angular_parameter a b ρ s (!lower) i hTip hAxis hER
    cases lower <;> exact H'
  have hV : ‖v-A‖=ρ := by
    have H' := E.cell_normal_norm_sub_center i s 0 1 1
    simpa only [mul_zero,Complex.ofReal_zero,zero_mul,add_zero,sub_zero,hPt,hCenter,hER,abs_of_pos hρ]
      using H'
  have hCircle : ‖w-cartPoint a b‖=ρ := by
    cases lower
    · exact hV
    · change ‖conj v-cartPoint a b‖=ρ
      have hc : conj (cartPoint a (-b))=cartPoint a b := by
        apply Complex.ext <;> simp
      rw [←hc,←map_sub,Complex.norm_conj]
      exact hV
  have hV' : (if lower then conj w else w)=v := by cases lower <;> simp only [w,Complex.conj_conj,ite_true,Bool.false_eq_true,ite_false]
  have hLocal := actual_d7_circle_H_radial_trace (w:=w) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    (chartUpper:=chartUpper)
    (chartLower:=chartLower) c ell lower T B hd hρ hCircle HT HS hNu hNl hPu hPl
    (by rwa [hV']) hPupper (by rwa [hV'])
  dsimp only at hLocal
  rw [hV'] at hLocal
  obtain ⟨_,hIn,hOut,hForward,hReverse⟩ := hLocal
  refine ⟨?_,?_,?_,?_⟩
  · intro τ hτ
    have hσ : orientation*τ=1 ∨ orientation*τ= -1 := by
      rcases hOri with h|h <;> rcases hτ with ht|ht <;> rw [h,ht] <;> norm_num
    exact E.cell_H_normal_of_whole_side_limits i s orientation τ hσ
      (by rw [hCenter,hER,hPt]; exact hIn) (by rw [hCenter,hER,hPt]; exact hOut)
  · intro U hU
    exact hIn.mono_left (nhdsWithin_mono v hU)
  · intro U hU
    exact hOut.mono_left (nhdsWithin_mono v hU)
  · have hNeg : (-1:ℝ)≠1 := by norm_num
    rcases hOri with hOri|hOri
    · have hp : bank 1=inRow := by norm_num [bank,hOri]
      have hm : bank (-1)=outRow := by norm_num [bank,hOri]
      have hDec : decide (orientation=1)=true := by simp [hOri]
      rw [hp,hm,hDec]
      exact hReverse
    · have hp : bank 1=outRow := by norm_num [bank,hOri]
      have hm : bank (-1)=inRow := by norm_num [bank,hOri]
      have hDec : decide (orientation=1)=false := by simp [hOri,hNeg]
      rw [hp,hm,hDec]
      exact hForward

end

#print axioms Nuttall.DeficitI.actual_d7_circle_H_native_normal_and_sector

end Nuttall.DeficitI
