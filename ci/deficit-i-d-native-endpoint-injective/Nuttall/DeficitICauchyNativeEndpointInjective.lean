import Nuttall.DeficitICauchyLensEndpointOffContour

/-! Injectivity of the actual native endpoint sources on their true
supports, including the 24 circle cells, two Airy collars and the
one affine outward ray. Padded representatives outside those supports
are not asserted to be injective. -/

noncomputable section

open Complex Set

namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

/- The existing normal-denominator estimate is already valid for
zero normal parameter when the two arclength parameters differ. -/
private theorem shortArc_injOn {γ v : ℝ → ℂ} {κ L : ℝ} (D : CauchyArcData γ v κ L) :
    InjOn γ (Icc 0 L) := by
  intro s hs t ht he
  by_contra hst
  obtain ⟨a,ha,haB⟩ := D.tangentDeriv
  have H := (cauchyArcPhysicalError_bounds D.curvature_nonneg D.short hs ht
    (Ne.symm hst) D.curveDeriv ha haB D.unit (0:ℝ)).1
  apply H
  simp [he]

theorem analyticSource_injOn_support
    (E : CauchyLensEndpointAssemblyData) (i : CauchyLensEndpointPiece) :
    InjOn (E.analyticSource i).point (E.analyticSource i).support := by
  intro s hs t ht he
  have hs' : s ∈ E.support i := E.analyticSource_support i ▸ hs
  have ht' : t ∈ E.support i := E.analyticSource_support i ▸ ht
  rw [E.analyticSource_point i hs',E.analyticSource_point i ht'] at he
  rcases i with k|k
  · exact shortArc_injOn (E.cellShort k) hs' ht' he
  · cases k with
    | none =>
      change E.outRay s = E.outRay t at he
      have hD : E.outRay s-E.outRay t = ((s-t : ℝ) : ℂ)*E.o :=
        cauchyCircleOutRay_sub E.chart.tip E.o E.ρ t s
      have hO : E.o ≠ 0 := norm_ne_zero_iff.mp (by rw [E.o_unit]; norm_num)
      have hZ : ((s-t : ℝ) : ℂ)*E.o = 0 := by rw [← hD,he,sub_self]
      have hR : s-t = 0 := by
        have H : ((s-t : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hZ).resolve_right hO
        exact_mod_cast H
      exact sub_eq_zero.mp hR
    | some k => exact shortArc_injOn ((E.collar k).shortData (E.short k)) hs' ht' he

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData
