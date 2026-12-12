import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

open Set

/-- Monotonicity on a closed interval from a
nonnegative derivative on its interior. -/
private theorem phaseAmplitude_monotone_aux
    {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b,
      HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := f') (convex_Icc a b) hcont ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact hpos t ht

/-- Amplitude comparison for a nondecreasing
real phase lift. Both linear combinations
c*theta + H and c*theta - H are monotone. -/
private theorem phaseAmplitude_compare_increasing
    (H H' theta theta' : ℝ → ℝ)
    {a b c : ℝ}
    (hc : 0 ≤ c)
    (hHcont : ContinuousOn H (Icc a b))
    (hθcont : ContinuousOn theta (Icc a b))
    (hHderiv : ∀ t ∈ Ioo a b,
      HasDerivAt H (H' t) t)
    (hθderiv : ∀ t ∈ Ioo a b,
      HasDerivAt theta (theta' t) t)
    (hsign : ∀ t ∈ Ioo a b, 0 ≤ theta' t)
    (hbound : ∀ t ∈ Ioo a b,
      |H' t| ≤ c * |theta' t|)
    {x y : ℝ}
    (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    |H y - H x| ≤ c * |theta y - theta x| := by

  have hscaled :
      ContinuousOn (fun t => c * theta t)
        (Icc a b) :=
    continuousOn_const.mul hθcont

  have hplus :
      MonotoneOn (fun t => c * theta t + H t)
        (Icc a b) := by
    refine phaseAmplitude_monotone_aux
      (f' := fun t => c * theta' t + H' t)
      (hscaled.add hHcont) ?_ ?_
    · intro t ht
      have hh :=
        ((hθderiv t ht).const_mul c).add
          (hHderiv t ht)
      change HasDerivAt
        (fun u => c * theta u + H u)
        (c * theta' t + H' t) t at hh
      exact hh
    · intro t ht
      have hh := hbound t ht
      rw [abs_of_nonneg (hsign t ht)] at hh
      have hlo := (abs_le.mp hh).1
      linarith only [hlo]

  have hminus :
      MonotoneOn (fun t => c * theta t - H t)
        (Icc a b) := by
    refine phaseAmplitude_monotone_aux
      (f' := fun t => c * theta' t - H' t)
      (hscaled.sub hHcont) ?_ ?_
    · intro t ht
      have hh :=
        ((hθderiv t ht).const_mul c).sub
          (hHderiv t ht)
      change HasDerivAt
        (fun u => c * theta u - H u)
        (c * theta' t - H' t) t at hh
      exact hh
    · intro t ht
      have hh := hbound t ht
      rw [abs_of_nonneg (hsign t ht)] at hh
      have hhi := (abs_le.mp hh).2
      linarith only [hhi]

  have hordered (u v : ℝ)
      (hu : u ∈ Icc a b)
      (hv : v ∈ Icc a b)
      (huv : u ≤ v) :
      |H v - H u| ≤
        c * |theta v - theta u| := by
    have hp := hplus hu hv huv
    have hm := hminus hu hv huv

    change
      c * theta u + H u ≤
        c * theta v + H v at hp
    change
      c * theta u - H u ≤
        c * theta v - H v at hm

    have hab :
        |H v - H u| ≤
          c * (theta v - theta u) := by
      apply abs_le.mpr
      constructor <;> linarith only [hp, hm]

    exact hab.trans
      (mul_le_mul_of_nonneg_left
        (le_abs_self (theta v - theta u)) hc)

  rcases le_total x y with hxy | hyx
  · exact hordered x y hx hy hxy
  · rw [abs_sub_comm (H y) (H x),
        abs_sub_comm (theta y) (theta x)]
    exact hordered y x hy hx hyx

/-- Amplitude comparison without constructing
an inverse of the phase.

The phase derivative has a fixed weak sign.
All analytic hypotheses are explicit. -/
theorem phaseAmplitude_compare
    (H H' theta theta' : ℝ → ℝ)
    {a b c : ℝ}
    (hc : 0 ≤ c)
    (hHcont : ContinuousOn H (Icc a b))
    (hθcont : ContinuousOn theta (Icc a b))
    (hHderiv : ∀ t ∈ Ioo a b,
      HasDerivAt H (H' t) t)
    (hθderiv : ∀ t ∈ Ioo a b,
      HasDerivAt theta (theta' t) t)
    (hsign :
      (∀ t ∈ Ioo a b, 0 ≤ theta' t) ∨
      (∀ t ∈ Ioo a b, theta' t ≤ 0))
    (hbound : ∀ t ∈ Ioo a b,
      |H' t| ≤ c * |theta' t|)
    {x y : ℝ}
    (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    |H y - H x| ≤ c * |theta y - theta x| := by

  rcases hsign with hup | hdown
  · exact phaseAmplitude_compare_increasing
      H H' theta theta' hc
      hHcont hθcont hHderiv hθderiv
      hup hbound hx hy

  · have hcontNeg :
        ContinuousOn (fun t => -theta t)
          (Icc a b) := hθcont.neg

    have hderivNeg : ∀ t ∈ Ioo a b,
        HasDerivAt (fun u => -theta u)
          (-theta' t) t := by
      intro t ht
      have hh := (hθderiv t ht).neg
      change HasDerivAt (fun u => -theta u)
        (-theta' t) t at hh
      exact hh

    have hsignNeg : ∀ t ∈ Ioo a b,
        0 ≤ -theta' t := by
      intro t ht
      exact neg_nonneg.mpr (hdown t ht)

    have hboundNeg : ∀ t ∈ Ioo a b,
        |H' t| ≤ c * |(-theta' t)| := by
      intro t ht
      simpa only [abs_neg] using hbound t ht

    have hh := phaseAmplitude_compare_increasing
      H H'
      (fun t => -theta t)
      (fun t => -theta' t)
      hc hHcont hcontNeg
      hHderiv hderivNeg
      hsignNeg hboundNeg hx hy

    change
      |H y - H x| ≤
        c * |(-theta y) - (-theta x)| at hh

    have heq :
        -theta y - (-theta x) =
          -(theta y - theta x) := by ring

    simpa only [heq, abs_neg] using hh

/-- Centered amplitude bound for any explicit
upper bound on the phase displacement. -/
theorem phaseAmplitude_from_center
    {H theta : ℝ → ℝ}
    {ec e c D : ℝ}
    (hc : 0 ≤ c)
    (hzero : H ec = 0)
    (hcompare :
      |H e - H ec| ≤
        c * |theta e - theta ec|)
    (hphase : |theta e - theta ec| ≤ D) :
    |H e| ≤ c * D := by
  rw [hzero, sub_zero] at hcompare
  exact hcompare.trans
    (mul_le_mul_of_nonneg_left hphase hc)

/-- Scaled derivative comparison as needed by D7.
The phase displacement is bounded by d, while
the derivative comparison has factor s*eps0. -/
theorem phaseAmplitude_scaled_from_center
    {H theta : ℝ → ℝ}
    {ec e s eps0 d : ℝ}
    (hs : 0 ≤ s)
    (heps : 0 ≤ eps0)
    (hzero : H ec = 0)
    (hcompare :
      |H e - H ec| ≤
        (s * eps0) * |theta e - theta ec|)
    (hphase : |theta e - theta ec| ≤ d) :
    |H e| ≤ (s * d) * eps0 := by
  calc
    |H e| ≤ (s * eps0) * d :=
      phaseAmplitude_from_center
        (mul_nonneg hs heps)
        hzero hcompare hphase
    _ = (s * d) * eps0 := by ring

end Nuttall.DeficitII
