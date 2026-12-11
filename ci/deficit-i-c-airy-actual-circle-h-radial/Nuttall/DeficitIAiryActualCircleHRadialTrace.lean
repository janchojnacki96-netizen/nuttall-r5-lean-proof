import Nuttall.DeficitIAiryActualSelectedCircleP
import Nuttall.DeficitIAiryActualLowerCirclePReflection
import Nuttall.DeficitIMellinActualSelectedCircleS
import Nuttall.DeficitIAiryCircleHRadialIdentification
import Nuttall.DeficitIAiryCircleCommonRowOrientation

/-! Actual regular-circle H value traces, with both true orientations.
The lower analytic P is reflected, but the lower S is independently
the same *physical row construction* in its actual local chart. -/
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

/-- Apply the existing regular S germ and ordinary P/N inverse
facts to the actual paired D7 value record. The only S premise is
continuity of the literal selected row (the proved actual S
lemma); the upper P premise is continuity of the literal shifted
actual P (the actual chosen-P lemma). Matrix inverses, inside/
outside values, and the D7 jump are not assumed. -/
theorem actual_d7_circle_H_radial_trace
    {n p : ℕ} {a b u h R lam ε d ρ κ c₀ K W M Xr δ Kmax L : ℝ}
    {χ : ℝ→ℝ} {chartUpper chartLower : ℂ→ℂ} {w : ℂ}
    (c : Fin p→ℂ) (ell : ℂ) (lower : Bool)
    (T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M)
    (B : D7CircleBudget (n:ℝ) ρ κ ε c₀ K W M)
    (hd : 0<d) (hρ : 0<ρ) (hCircle : ‖w-cartPoint a b‖=ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a)) :
    let v := if lower then conj w else w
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
    T.Nu=actualD7OuterUnit a b d χ (deriv χ) w →
    T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w) →
    d7CircleUpper T=Pupper w →
    T.Pl=lowerParametrixReflection Pupper (conj w) →
    v∉curvedCut b χ →
    ContinuousAt Pupper w → ContinuousAt S v →
    ‖v-A‖=ρ ∧
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] v) (𝓝 inRow) ∧
    Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] v) (𝓝 outRow) ∧
    outRow=inRow ᵥ* d7CircleJump T lower false ∧
    inRow=outRow ᵥ* d7CircleJump T lower true := by
  intro v A chart φ Pupper P N S H inRow outRow hNu hNl hPu hPl hOff hPupper hS
  have hCircleV : ‖v-A‖=ρ := by
    cases lower
    · simpa only [v,A,Bool.false_eq_true,ite_false] using hCircle
    · change ‖conj w-cartPoint a (-b)‖=ρ
      have hc : conj (cartPoint a b)=cartPoint a (-b) := by
        apply Complex.ext <;> simp
      rw [←hc,←map_sub,Complex.norm_conj]
      exact hCircle
  have hP : ContinuousAt (fun z => (P z)⁻¹) v := by
    cases lower
    · have HH := actualD7UpperCircleValue_inverse_continuousAt_of_D7 T B hPu hPupper
      simpa only [P,v,Bool.false_eq_true,ite_false,Pupper] using HH
    · have HH := (actualD7LowerCircleValue_continuousAt_of_upper T B hPl hPupper).2
      simpa only [P,v,ite_true,Pupper] using HH
  have hNInv (z : ℂ) :
      (N z)⁻¹=(↑(actualD7OuterUnit a b d χ (deriv χ) z)⁻¹ : Mat) := by
    apply Matrix.inv_eq_left_inv
    exact (actualD7OuterUnit a b d χ (deriv χ) z).inv_val
  have hN : ContinuousAt (fun z => (N z)⁻¹) v := by
    have hEq : (fun z => (N z)⁻¹)=physicalMellinOuterModelInv a b d χ := by
      funext z
      exact (hNInv z).trans (actualD7OuterUnit_value a b d χ (deriv χ) z).2
    rw [hEq]
    exact (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ.le HT HS hOff).1
  obtain ⟨hIn,hOut⟩ := physical_circle_H_radial_side_limits
    (S:=S) (P:=P) (N:=N) (A:=A) (ρ:=ρ) hS hP hN
  have hNV : actualD7OuterUnit a b d χ (deriv χ) v=(if lower then T.Nl else T.Nu) := by
    cases lower
    · simpa only [v,Bool.false_eq_true,ite_false] using hNu.symm
    · simpa only [v,ite_true] using hNl.symm
  have hPV : P v=(if lower then T.Pl else d7CircleUpper T) := by
    cases lower
    · simpa only [P,v,Bool.false_eq_true,ite_false] using hPu.symm
    · simpa only [P,v,ite_true] using hPl.symm
  have hJ := d7CircleJump_common_row_orientations T B lower (S v)
  have hi : inRow=(S v ᵥ* (P v)⁻¹) := rfl
  have ho : outRow=(S v ᵥ* (N v)⁻¹) := rfl
  refine ⟨hCircleV,hIn,hOut,?_,?_⟩
  · simpa only [ho,hi,hNInv,hNV,hPV] using hJ.1
  · simpa only [ho,hi,hNInv,hNV,hPV] using hJ.2

end

#print axioms Nuttall.DeficitI.actual_d7_circle_H_radial_trace

end Nuttall.DeficitI
