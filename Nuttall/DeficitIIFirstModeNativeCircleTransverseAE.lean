import Nuttall.DeficitIIFirstModeEndpointFrameRegularAE
import Nuttall.DeficitIActualNativeCircleHeightEventMarks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
noncomputable section

/-- On the original refined circle measure, avoid the physical
contacts and finite shared height marks at once. The surviving native
tangent is transverse to the height levels, with the original orientation. -/
theorem firstMode_native_circle_ae_transverse_of_finite_marks
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (tip : Bool) (cell : Fin 24)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count)
    (J : Set ℂ) {levels : Set ℝ} (hLevels : levels.Finite) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),k⟩
    let A := d10StoppedSource E N R i
    (A.closedSource ∩ J).Finite →
    ∀ᵐ s ∂volume.restrict A.support,
      s ∈ (E tip).interior (.inl cell) ∧ A.point s ∈ A.closedSource ∧
        A.point s ∉ J ∧ (A.point s).im ∉ levels ∧
        (A.point s).im ≠ (E tip).chart.tip.im-(E tip).ρ ∧
        (A.point s).im ≠ (E tip).chart.tip.im+(E tip).ρ ∧
        (A.tangent s).im ≠ 0 ∧ (A.point s).re ≠ (E tip).chart.tip.re := by
  intro i A hJ
  let P := (E tip).cellPoint cell
  let H := fun s : ℝ => (P s).im
  let L := levels ∪ ({(E tip).chart.tip.im-(E tip).ρ,
    (E tip).chart.tip.im+(E tip).ρ}:Set ℝ)
  let F : Set ℝ := {0,(E tip).cellLen cell} ∪
    (Icc 0 ((E tip).cellLen cell) ∩ ((deriv H) ⁻¹' {0} ∪ H ⁻¹' L))
  have hF : F.Finite :=
    (actual_circle_native_finite_parameter_event_marks (E tip) cell hLevels).1
  have hNo : ∀ᵐ s ∂volume.restrict A.support, s ∉ F := by
    refine ae_iff.mpr ?_
    have hzero : (volume : Measure ℝ) F = 0 := hF.countable.measure_zero volume
    have hrestrict : (volume.restrict A.support) F = 0 := by
      rw [Measure.restrict_apply hF.measurableSet]
      exact measure_mono_null inter_subset_left hzero
    rw [show {x : ℝ | ¬ (x ∉ F)} = F by ext x; simp]
    exact hrestrict
  have hReg := firstMode_native_frame_arc_ae_regular_of_finite_contacts
    (E:=E) (N:=N) (R:=R) tip (.inl cell) k J hJ
  have hSupport : A.support = (E tip).support (.inl cell) :=
    (E tip).analyticSource_support (.inl cell)
  have hSuppAE : ∀ᵐ s ∂volume.restrict A.support, s ∈ A.support := by
    apply ae_restrict_mem
    rw [hSupport]
    change MeasurableSet (Icc (0:ℝ) ((E tip).cellLen cell))
    exact measurableSet_Icc
  filter_upwards [hReg,hNo,hSuppAE] with s hR hAvoid hs
  have hs₀ : s∈(E tip).support (.inl cell) := by rw [← hSupport]; exact hs
  have hsI : s ∈ Icc 0 ((E tip).cellLen cell) := hs₀
  have hP : A.point s = P s := (E tip).analyticSource_point (.inl cell) hs₀
  have hV : A.tangent s = (E tip).cellVel cell s :=
    (E tip).analyticSource_tangent (.inl cell) hs₀
  have hD : deriv H s ≠ 0 := fun h =>
    hAvoid (Or.inr ⟨hsI,Or.inl h⟩)
  have hL : H s ∉ L := fun h =>
    hAvoid (Or.inr ⟨hsI,Or.inr h⟩)
  obtain ⟨hDer,hX⟩ := actual_circle_native_height_velocity (E tip) cell s
  change deriv H s = ((E tip).cellVel cell s).im at hDer
  refine ⟨hR.1,hR.2.1,hR.2.2,?_,?_,?_,?_,?_⟩
  · rw [hP]
    exact fun h => hL (Or.inl h)
  · rw [hP]
    exact fun h => hL (Or.inr (Or.inl h))
  · rw [hP]
    exact fun h => hL (Or.inr (Or.inr h))
  · rw [hV,←hDer]
    exact hD
  · intro h
    rw [hP] at h
    have hSub : ((P s)-(E tip).chart.tip).re=0 := by
      rw [Complex.sub_re,h,sub_self]
    have hMul : (E tip).ρ*((E tip).cellVel cell s).im=0 := hX.trans hSub
    exact hD (hDer.trans ((mul_eq_zero.mp hMul).resolve_left (E tip).ρ_pos.ne'))

end
end Nuttall.DeficitII
