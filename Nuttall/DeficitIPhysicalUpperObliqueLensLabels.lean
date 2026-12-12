import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Mathlib.Tactic
import Nuttall.DeficitIPhysicalObliqueSeamCancel

namespace Nuttall.DeficitI

open Complex Filter Set
open scoped Topology
noncomputable section

/-- Local angular sectors on the two sides of an incoming oblique
ray. The sign exactly matches the Airy oriented trace table. -/
def physicalUpperObliqueOpenSide (upper plus : Bool) (l : ℂ) : Prop :=
  if upper then
    if plus then l.arg < 2*Real.pi/3 else 2*Real.pi/3 < l.arg
  else
    if plus then l.arg < -(2*Real.pi/3) else -(2*Real.pi/3) < l.arg

theorem physical_upper_oblique_lens_label_eventually
    {l₀ : ℂ} (hSlit : l₀ ∈ slitPlane) (upper : Bool)
    (hAngle : l₀.arg = if upper then 2*Real.pi/3 else -(2*Real.pi/3)) :
    ∀ᶠ l in 𝓝 l₀, ∀ side : Bool, physicalUpperObliqueOpenSide upper side l →
      physicalUpperDiskLensRegion l = physicalUpperObliqueRegion upper side := by
  have ht : Tendsto Complex.arg (𝓝 l₀) (𝓝 l₀.arg) := Complex.continuousAt_arg hSlit
  cases upper
  · have hl : l₀.arg < 2*Real.pi/3 := by
      simp only [Bool.false_eq_true,if_false] at hAngle
      linarith only [hAngle,Real.pi_pos]
    filter_upwards [ht.eventually (Iio_mem_nhds hl)] with l hl
    change l.arg < 2*Real.pi/3 at hl
    intro side hs
    cases side
    · change -(2*Real.pi/3) < l.arg at hs
      simp [physicalUpperDiskLensRegion,physicalUpperObliqueRegion,not_lt_of_ge hl.le,
        not_lt_of_ge hs.le]
    · change l.arg < -(2*Real.pi/3) at hs
      simp [physicalUpperDiskLensRegion,physicalUpperObliqueRegion,not_lt_of_ge hl.le,hs]
  · have hl : -(2*Real.pi/3) < l₀.arg := by
      simp only [ite_true] at hAngle
      linarith only [hAngle,Real.pi_pos]
    filter_upwards [ht.eventually (Ioi_mem_nhds hl)] with l hl
    change -(2*Real.pi/3) < l.arg at hl
    intro side hs
    cases side
    · change 2*Real.pi/3 < l.arg at hs
      simp [physicalUpperDiskLensRegion,physicalUpperObliqueRegion,hs]
    · change l.arg < 2*Real.pi/3 at hs
      simp [physicalUpperDiskLensRegion,physicalUpperObliqueRegion,not_lt_of_ge hs.le,
        not_lt_of_ge hl.le]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_oblique_lens_label_eventually
