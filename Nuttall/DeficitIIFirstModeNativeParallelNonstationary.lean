import Nuttall.DeficitIIFirstModeNativeMiddleNonstationary
import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The signed parallel height increment holds between arbitrary arclength
indices, not just from a point to the stopped endpoint. In particular
the true physical height cannot be stationary on a parallel interior. -/
theorem firstMode_parallel_actualStop_signed_height_derivative
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (tip bank : Bool)
    (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S) :
    let j := endpointLensUpper tip bank
    let m := q.c₁*ρ
    let d := q.C₁*ρ
    let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength u (2*d) stop
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      u (2*d) (d/2) q.S
    let V := d8LensTurnSpeedCap dlo
    ∀ {s w : ℝ}, s ∈ Ioo 0 L → HasDerivAt (fun t => (P t).im) w s →
      q.my/V ≤ (-sideSign tip)*w := by
  intro j m d u L P V s w hs hw
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have H := D.regular_lensParallel j hρ q.c₁_pos hC hSmall hdlo hdhi hLower hUpper
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hm : 0 ≤ m := mul_nonneg q.c₁_pos.le hρ.le
  have hlow : m < 2*(q.C₁*ρ) := by
    have H₁ := mul_le_mul_of_nonneg_right hSmall hρ.le
    have H₂ := mul_pos q.c₁_pos hρ
    change q.c₁*ρ < _
    nlinarith only [H₁,H₂]
  have hHor (r : ℝ) (hr : 2*(q.C₁*ρ) ≤ r) :
      D.Z (lensTransition ρ q.c₁ q.C₁ j r) = D.Z (lensHorizontal m j r) :=
    congrArg D.Z (lensTransition_right_value_D ρ q.c₁ q.C₁ r j hρ q.c₁_pos hC hSmall hr).1
  let y := fun t => (-sideSign tip)*(P t).im
  have hdy : HasDerivAt y ((-sideSign tip)*w) s := hw.const_mul _
  have hRate : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      b-a ≤ (V/q.my)*(y b-y a) := by
    intro a ha b hb hab
    let i := cauchyCurveArclengthInv u (2*d) (d/2) q.S a
    let k := cauchyCurveArclengthInv u (2*d) (d/2) q.S b
    have hi : i ∈ Icc (2*(q.C₁*ρ)) stop := H.inverse_mem ha
    have hk : k ∈ Icc (2*(q.C₁*ρ)) stop := H.inverse_mem hb
    have hik : i ≤ k := H.inverse_strictMonoOn.monotoneOn ha hb hab
    have ht : b-a ≤ V*(k-i) := H.arclength_sub_le_inv_sub ha hb hab
    have hh : q.my*(k-i) ≤ y b-y a := by
      change q.my*(k-i) ≤ (-sideSign tip)*(D.Z (lensTransition ρ q.c₁ q.C₁ j k)).im -
        (-sideSign tip)*(D.Z (lensTransition ρ q.c₁ q.C₁ j i)).im
      rw [hHor k hk.1,hHor i hi.1]
      simpa only [mul_sub] using d8PhysicalParallelLens_signedHeight_increment
        C j hm hlow hUpper.le hi hk hik
    calc
      b-a ≤ V*(k-i) := ht
      _ = (V/q.my)*(q.my*(k-i)) := by field_simp [q.my_pos.ne']
      _ ≤ (V/q.my)*(y b-y a) := mul_le_mul_of_nonneg_left hh (div_nonneg hV.le q.my_pos.le)
  have hlo := firstMode_native_height_derivative_lower y hs hdy hRate
  have hlo' : q.my ≤ V*((-sideSign tip)*w) := by
    have hq : 1 ≤ (V*((-sideSign tip)*w))/q.my := by
      calc
        1 ≤ (V/q.my)*((-sideSign tip)*w) := hlo
        _ = _ := by ring
    simpa only [one_mul] using (le_div_iff₀ q.my_pos).mp hq
  exact (div_le_iff₀ hV).2 (by simpa only [mul_comm] using hlo')

end
end Nuttall.DeficitII
