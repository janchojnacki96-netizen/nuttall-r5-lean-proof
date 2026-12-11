import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

namespace Nuttall.DeficitI
open Set

/-- Between adjacent critical radii the true physical height is
strictly monotone up to the endpoints; their derivatives may be
zero. The finite schedule can thus be split at critical values
without asking for an inverse derivative at turning points. -/
theorem strict_height_on_each_critical_gap
    {a b : ℝ} {h : ℝ→ℝ}
    (hc : ContinuousOn h (Icc a b))
    (h' : ContinuousOn (deriv h) (Ioo a b))
    (hn : ∀ t ∈ Ioo a b, deriv h t≠0) :
    StrictMonoOn h (Icc a b) ∨ StrictAntiOn h (Icc a b) := by
  classical
  have hConn : IsPreconnected (Ioo a b) := (convex_Ioo a b).isPreconnected
  by_cases hp : ∃ t∈Ioo a b, 0<deriv h t
  · obtain ⟨t,ht,hv⟩ := hp
    left
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    intro s hs
    have hs' : s∈Ioo a b := by simpa only [interior_Icc] using hs
    by_contra! hs0
    obtain ⟨x,hx,he⟩ := hConn.intermediate_value hs' ht h'
      (show (0:ℝ)∈Icc (deriv h s) (deriv h t) from ⟨hs0,hv.le⟩)
    exact hn x hx he
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) hc
    intro s hs
    have hs' : s∈Ioo a b := by simpa only [interior_Icc] using hs
    exact lt_of_le_of_ne (le_of_not_gt (fun hh => hp ⟨s,hs',hh⟩)) (hn s hs')

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.strict_height_on_each_critical_gap
