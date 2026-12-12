import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyJoinedEndpointStripLabels

/-! On the actual horizontal overlap, the offsets between the two
verified old rails belong to the strict endpoint chart. The same
Q computed from the physical chart is used, with no extra tube. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation

set_option autoImplicit false

/-- Exact bound of an interior old-rail offset, using the checked
signed-height margin and the strict zero of the actual cut. -/
theorem d8ActualOverlap_betweenRails_abs_le
    {q : Scales} {F F₁ : ℂ → ℂ} {χ : ℝ → ℝ} {Y : Set ℝ}
    {σ y a b e μ : ℝ} (B : HorizontalStrip F F₁ χ Y σ q.η q.m q.M)
    (hy : y∈Y) (ha : a∈Icc (-q.η) q.η) (hb : b∈Icc (-q.η) q.η)
    (he : e∈Icc a b)
    (hA : signedHeight F χ σ y a = -μ) (hB : signedHeight F χ σ y b = μ) :
    |e| ≤ μ/q.m := by
  have hzero : (0:ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le,q.η_pos.le⟩
  have hz : signedHeight F χ σ y 0=0 := by simp [signedHeight,B.zero_height y hy]
  have hleft := (horizontalStrip_signedHeight_margin B hy hzero ha).1
  have hright := (horizontalStrip_signedHeight_margin B hy hzero hb).1
  change q.m*|a-0| ≤ |signedHeight F χ σ y a-signedHeight F χ σ y 0| at hleft
  rw [sub_zero,hA,hz,sub_zero,abs_neg] at hleft
  change q.m*|b-0| ≤ |signedHeight F χ σ y b-signedHeight F χ σ y 0| at hright
  rw [sub_zero,hB,hz,sub_zero] at hright
  have hm : 0 ≤ μ := by
    have h := (horizontalStrip_increment B hy ha hb (he.1.trans he.2)).1
    rw [hA,hB] at h
    linarith only [h,mul_nonneg q.m_pos.le (sub_nonneg.mpr (he.1.trans he.2))]
  rw [abs_of_nonneg hm] at hleft hright
  have hLa : |a| ≤ μ/q.m := (le_div_iff₀ q.m_pos).mpr (by simpa only [mul_comm] using hleft)
  have hRb : |b| ≤ μ/q.m := (le_div_iff₀ q.m_pos).mpr (by simpa only [mul_comm] using hright)
  exact abs_le.mpr ⟨(abs_le.mp hLa).1.trans he.1,he.2.trans (abs_le.mp hRb).2⟩

/-- Interior offsets bounded by the exact rail width have strict
physical and model clearance on the fixed common-axis band. -/
theorem d8ActualOverlap_admit_endpoint_chart
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) (χ : ℝ → ℝ) {ρ y e : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hχ : ∀ t∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(t:ℂ))).im=(E tip).chart.Z (-(t:ℂ)))
    (hy : y∈axisHeights Q (E tip).chart.Z)
    (hρ : ρ∈Ioc 0 Q.ρmax) (he : e∈Icc (-Q.η) Q.η)
    (hRail : |e|≤Q.c₁*ρ/Q.m) :
    d8ActualStoppedEndpointChartRegion E Q F tip (shiftedPoint χ y e) := by
  let Z := (E tip).chart.Z
  let A := (E tip).chart.tip
  obtain ⟨t,ht,hte⟩ := hy
  change (Z (-(t:ℂ))).im=y at hte
  let x := Z (-(t:ℂ))
  let z := shiftedPoint χ y e
  have hxZ : graphPoint χ y=x := by
    have h := hχ t ht
    change graphPoint χ (Z (-(t:ℂ))).im=x at h
    rwa [hte] at h
  have heZ : z=x+(e:ℂ) := by simp only [z,shiftedPoint,hxZ]
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hR : 0<Q.R := (mul_pos Q.V_pos (Q.t₀_pos.trans Q.t₀_lt_t₁)).trans Q.physical_clearance
  have ht0 : 0≤t := Q.t₀_pos.le.trans ht.1
  have htS : -(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht0] using ht.2.trans Q.t₁_lt_S.le
  have hX := C.distortion 0 (mem_closedBall_self hS.le) (-(t:ℂ)) htS
  rw [C.zero,sub_zero,norm_neg,Complex.norm_of_nonneg ht0] at hX
  have hxV : ‖x-A‖≤Q.V*t := hX
  have hη := (min_le_left _ _ : Q.η≤(Q.R-Q.V*Q.t₁)/2)
  have hM : |e|≤Q.η := abs_le.mpr he
  have hz0 : ‖z-A‖≤Q.V*Q.t₁+Q.η := by
    rw [heZ,show x+(e:ℂ)-A=(x-A)+(e:ℂ) by ring]
    exact (norm_add_le _ _).trans (add_le_add
      (hxV.trans (mul_le_mul_of_nonneg_left ht.2 Q.V_pos.le))
      (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hM))
  have hzR : ‖z-A‖<Q.R := hz0.trans_lt (by linarith only [hη,Q.physical_clearance])
  have hzC : z∈closedBall A Q.R := mem_closedBall.mpr
    (by simpa only [dist_eq_norm] using hzR.le)
  have hxC : x∈closedBall A Q.R := mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact hxV.trans ((mul_le_mul_of_nonneg_left ht.2 Q.V_pos.le).trans Q.physical_clearance.le))
  have hV := (convex_closedBall A Q.R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (C.forward w hw).1.hasDerivWithinAt)
    (fun w hw => (C.forward w hw).2.1) hxC hzC
  have hFx : F tip x=-(t:ℂ) := C.right _ htS
  have hD : ‖F tip z-F tip x‖≤Q.U*|e| := by
    have hDiff : z-x=(e:ℂ) := by rw [heZ]; ring
    rw [hDiff,Complex.norm_real,Real.norm_eq_abs] at hV
    exact hV
  have hUse := (mul_le_mul_of_nonneg_left hRail Q.U_pos.le).trans (Q.drift_of_rho hρ)
  have hFxN : ‖F tip x‖=t := by rw [hFx,norm_neg,Complex.norm_of_nonneg ht0]
  have hModel : ‖F tip z‖≤Q.t₁+Q.e := by
    have H := norm_add_le (F tip z-F tip x) (F tip x)
    rw [sub_add_cancel,hFxN] at H
    exact H.trans (by linarith only [hD.trans hUse,ht.2])
  have hE : Q.e≤(Q.S-Q.t₁)/2 := min_le_right _ _
  exact ⟨hzR,hModel.trans_lt (by linarith only [hE,Q.t₁_lt_S])⟩

end Nuttall.DeficitI
