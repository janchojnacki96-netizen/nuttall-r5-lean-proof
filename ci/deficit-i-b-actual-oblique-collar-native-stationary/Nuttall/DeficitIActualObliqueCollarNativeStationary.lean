import Nuttall.DeficitICauchyNativeEndpointInjective

namespace Nuttall.DeficitI
open Complex Set
noncomputable section

/-- Convert true radial stationarity of a literal oblique collar to
stationarity of the same native arclength curve. Positive speed
normalization preserves exactly the zero set of the height component. -/
theorem actual_collar_native_stationary_iff
    {C : CauchyLensEndpointChart} {ρ : ℝ}
    (T : CauchyLensEndpointCollar C ρ) {s : ℝ} (hs : s∈Icc 0 T.len) :
    (T.velocity s).im=0 ↔
      (C.velocity T.side (T.curveIndex s)).im=0 := by
  let v := C.velocity T.side (T.curveIndex s)
  have hnv : v ≠ 0 := T.regular.regular _ (T.regular.compact_subset (T.curveIndex_mem hs))
  change (‖v‖⁻¹ • v).im=0 ↔ v.im=0
  rw [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (inv_ne_zero ((norm_pos_iff.mpr hnv).ne')),
    fun h => by rw [h,mul_zero]⟩

theorem actual_collar_native_stationary_height_levels
    (E : CauchyLensEndpointAssemblyData) (k : Bool) :
    let T := E.collar k
    let C := E.chart
    let A := E.analyticSource (Sum.inr (some k))
    let K := {r∈Icc T.start T.stop | (C.velocity T.side r).im=0}
    let S := {s∈A.support | (A.tangent s).im=0}
    K.Finite → S.Finite ∧ ((fun s => (A.point s).im) '' S) ⊆ ((fun r => (C.point T.side r).im) '' K) := by
  intro T C A K S hK
  have hsupp : A.support = Icc 0 T.len := E.analyticSource_support (Sum.inr (some k))
  have hImage : T.curveIndex '' S ⊆ K := by
    rintro r ⟨s,hs,rfl⟩
    have hsl : s∈Icc 0 T.len := hsupp ▸ hs.1
    have hzero : (T.velocity s).im=0 := by
      have hs' : s∈E.support (Sum.inr (some k)) := by
        change s∈Icc 0 T.len
        exact hsl
      have he : A.tangent s=T.velocity s := E.analyticSource_tangent (Sum.inr (some k)) hs'
      have hz : (A.tangent s).im=0 := hs.2
      rwa [he] at hz
    exact ⟨T.curveIndex_mem hsl,(actual_collar_native_stationary_iff T hsl).mp hzero⟩
  have hInj : InjOn T.curveIndex S := by
    intro s hs t ht he
    exact T.regular.inverse_strictMonoOn.injOn (hsupp ▸ hs.1) (hsupp ▸ ht.1) he
  refine ⟨(hK.subset hImage).of_finite_image hInj,?_⟩
  rintro y ⟨s,hs,rfl⟩
  refine ⟨T.curveIndex s,hImage ⟨s,hs,rfl⟩,?_⟩
  have hS : s∈E.support (Sum.inr (some k)) := by
    change s∈Icc 0 T.len
    exact hsupp ▸ hs.1
  have hp := E.analyticSource_point (Sum.inr (some k)) hS
  exact congrArg Complex.im ((T.point_index s).symm.trans hp.symm)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_collar_native_stationary_iff
#print axioms Nuttall.DeficitI.actual_collar_native_stationary_height_levels
