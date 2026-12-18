import Nuttall.DeficitIIHankelObstruction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Field.Basic

namespace Nuttall.DeficitII

open Set

/-- Opposite quotient signs force a negative numerator
at one of the two test points. No denominator sign
is assumed. -/
theorem negative_of_opposite_quotients
    (f g : ℝ → ℝ)
    {a b xminus xplus : ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hnz : ∀ t ∈ Icc a b, g t ≠ 0)
    (hxminus : xminus ∈ Icc a b)
    (hxplus : xplus ∈ Icc a b)
    (hminus : f xminus / g xminus < 0)
    (hplus : 0 < f xplus / g xplus) :
    f xminus < 0 ∨ f xplus < 0 := by
  rcases div_neg_iff.mp hminus with
    ⟨_, hgminus⟩ | ⟨hfminus, _⟩
  · rcases div_pos_iff.mp hplus with
      ⟨_, hgplus⟩ | ⟨hfplus, _⟩
    · have hzero : (0 : ℝ) ∈ g '' Icc a b :=
        isPreconnected_Icc.intermediate_value
          hxminus hxplus hg
          ⟨hgminus.le, hgplus.le⟩
      obtain ⟨t, ht, hgt⟩ := hzero
      exact False.elim (hnz t ht hgt)
    · exact Or.inr hfplus
  · exact Or.inl hfminus

/-- Tempo §9: the two quotient tests use exactly the
same rank p and integration level 2*q.

The parameter-to-kernel map t is arbitrary.
Its positivity is required at both test points. -/
theorem not_rr_of_opposite_wronskian_quotients
    {q p : ℕ}
    (hp : 1 ≤ p)
    (g t : ℝ → ℝ)
    {a b xminus xplus : ℝ}
    (hg : ContinuousOn g (Icc a b))
    (hnz : ∀ x ∈ Icc a b, g x ≠ 0)
    (hxminus : xminus ∈ Icc a b)
    (hxplus : xplus ∈ Icc a b)
    (htminus : 0 < t xminus)
    (htplus : 0 < t xplus)
    (hminus :
      (kernelMinorSign p *
        wronskian (psi (2 * q)) p (t xminus))
        / g xminus < 0)
    (hplus :
      0 < (kernelMinorSign p *
        wronskian (psi (2 * q)) p (t xplus))
        / g xplus) :
    ¬ reverseSignRegular (psi (2 * q)) p := by
  rcases negative_of_opposite_quotients
    (fun x =>
      kernelMinorSign p *
        wronskian (psi (2 * q)) p (t x))
    g hg hnz hxminus hxplus hminus hplus
    with hneg | hneg
  · exact
      Nuttall.deficitII_not_reverseSignRegular_of_negative_wronskian
        hp htminus hneg
  · exact
      Nuttall.deficitII_not_reverseSignRegular_of_negative_wronskian
        hp htplus hneg

end Nuttall.DeficitII
