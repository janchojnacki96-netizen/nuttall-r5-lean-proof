import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot

/-- Outside both true closed disks, the original physical Mellin
source is either strict regular K or one of the actual stopped rays
at strictly positive native parameter. There is no extra source
component in a horizontal slice, nor a gap at a stopped tip. -/
theorem actual_original_source_outside_disks_cut_or_open_native_ray
    (E : Bool→CauchyLensEndpointAssemblyData) {a b ρ : ℝ} {χ : ℝ→ℝ}
    (hb : 0<b) (hρ : 0<ρ) (hEnds : χ (-b)=a ∧ χ b=a)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    {w : ℂ} (hDisk : ∀ t, (E t).ρ<‖w-(E t).chart.tip‖)
    (hSource : w∈range (physicalMomentPoint a b χ)) :
    (∃ y∈Ioo (-b) b, w=cartPoint (χ y) y) ∨
      ∃ tip : Bool, ∃ s>0, w=(E tip).outRay s := by
  rw [physicalMomentPoint_range_eq hEnds] at hSource
  rcases hSource with hw|hr
  · have he : w=cartPoint (χ w.im) w.im := by
      apply Complex.ext
      · rw [cartPoint_re]; exact hw.2
      · rw [cartPoint_im]
    have hY : w.im∈Ioo (-b) b := by
      constructor
      · apply lt_of_le_of_ne hw.1.1
        intro hh
        have hD := hDisk false
        rw [hTip,hRadius,he,←hh,hEnds.1] at hD
        change ρ<‖cartPoint a (-b)-cartPoint a (-b)‖ at hD
        rw [sub_self,norm_zero] at hD
        exact (not_le_of_gt hρ) hD.le
      · apply lt_of_le_of_ne hw.1.2
        intro hh
        have hD := hDisk true
        rw [hTip,hRadius,he,hh,hEnds.2] at hD
        change ρ<‖cartPoint a b-cartPoint a b‖ at hD
        rw [sub_self,norm_zero] at hD
        exact (not_le_of_gt hρ) hD.le
    exact Or.inl ⟨w.im,hY,he⟩
  · right
    have hwre : w.re=a := hr.1
    rcases hr.2 with hy|hy
    · let t := -b-w.im
      have ht : 0≤t := sub_nonneg.mpr hy
      have hEq : w-cartPoint a (-b)=-(t:ℂ)*I := by
        apply Complex.ext
        · simp [Complex.sub_re,cartPoint_re,Complex.mul_re,hwre]
        · simp [Complex.sub_im,cartPoint_im,Complex.mul_im,t] <;> ring
      have hD := hDisk false
      rw [hRadius,hTip] at hD
      change ρ<‖w-cartPoint a (-b)‖ at hD
      rw [hEq,Complex.norm_mul,norm_neg,Complex.norm_of_nonneg ht,Complex.norm_I,mul_one] at hD
      refine ⟨false,t-ρ,sub_pos.mpr hD,?_⟩
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
      rw [hRadius,hTip,hOut]
      change w=cartPoint a (-b)+(-I)*((ρ+(t-ρ):ℝ):ℂ)
      rw [show ρ+(t-ρ)=t by ring]
      calc
        w = cartPoint a (-b)+(w-cartPoint a (-b)) := by ring
        _ = _ := by rw [hEq] <;> ring
    · let t := w.im-b
      have ht : 0≤t := sub_nonneg.mpr hy
      have hEq : w-cartPoint a b=(t:ℂ)*I := by
        apply Complex.ext
        · simp [Complex.sub_re,cartPoint_re,Complex.mul_re,hwre]
        · simp [Complex.sub_im,cartPoint_im,Complex.mul_im,t]
      have hD := hDisk true
      rw [hRadius,hTip] at hD
      change ρ<‖w-cartPoint a b‖ at hD
      rw [hEq,Complex.norm_mul,Complex.norm_of_nonneg ht,Complex.norm_I,mul_one] at hD
      refine ⟨true,t-ρ,sub_pos.mpr hD,?_⟩
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
      rw [hRadius,hTip,hOut]
      change w=cartPoint a b+I*((ρ+(t-ρ):ℝ):ℂ)
      rw [show ρ+(t-ρ)=t by ring]
      calc
        w = cartPoint a b+(w-cartPoint a b) := by ring
        _ = _ := by rw [hEq] <;> ring

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_original_source_outside_disks_cut_or_open_native_ray
