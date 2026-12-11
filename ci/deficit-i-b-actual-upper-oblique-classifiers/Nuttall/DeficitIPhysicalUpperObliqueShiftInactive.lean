import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Set
open scoped Topology
noncomputable section

/-- The local outgoing wedge between a right-half-plane vertical
reference and the positive auxiliary ray cannot reach either of the
two oblique incoming rays. In fact it is inactive in an open model
neighborhood of each nonzero oblique point, for every such reference.
This does not choose or assert existence of a radial reference. -/
theorem physical_upper_oblique_shift_inactive_eventually
    {l₀ : ℂ} (hSlit : l₀ ∈ slitPlane) (upper : Bool)
    (hAngle : l₀.arg = if upper then 2*Real.pi/3 else -(2*Real.pi/3)) :
    ∀ᶠ l in 𝓝 l₀, (∀ v : ℂ, 0 < v.re → ¬ (v.arg < l.arg ∧ l.arg < 0)) := by
  have hCont : ContinuousAt Complex.arg l₀ := Complex.continuousAt_arg hSlit
  cases upper
  · have hx : l₀.arg < -(Real.pi/2) := by
      simp only [Bool.false_eq_true,if_false] at hAngle
      linarith only [hAngle,Real.pi_pos]
    have hT : Tendsto Complex.arg (𝓝 l₀) (𝓝 l₀.arg) := hCont
    filter_upwards [hT.eventually (Iio_mem_nhds hx)] with l hl
    change l.arg < -(Real.pi/2) at hl
    intro v hv h
    have H := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
    linarith only [hl,h.1,H.1]
  · have hx : 0 < l₀.arg := by
      simp only [ite_true] at hAngle
      linarith only [hAngle,Real.pi_pos]
    have hT : Tendsto Complex.arg (𝓝 l₀) (𝓝 l₀.arg) := hCont
    filter_upwards [hT.eventually (Ioi_mem_nhds hx)] with l hl
    change 0 < l.arg at hl
    intro v _ h
    exact lt_asymm hl h.2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_shift_inactive_eventually
