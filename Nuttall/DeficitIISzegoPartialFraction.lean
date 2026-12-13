import Nuttall.DeficitIILowerEndpointGraph
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Interval Topology

noncomputable section

/-- The actual sheet satisfies the two rational
uniformization identities. -/
theorem tempoSzego_sheet_relations
    {a b u h : ℝ} {w T : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hb2 : b^2 = 4*u*h)
    (hw : w.im ≠ 0)
    (hT : T^2 = radicand a b w) :
    let v := rootSheet a u w T
    v.im ≠ 0 ∧ v ≠ 0 ∧
      w = (a : ℂ) - (u : ℂ)*v + (h : ℂ)/v ∧
      T = (u : ℂ)*v + (h : ℂ)/v := by

  intro v

  have hvi : v.im ≠ 0 :=
    rootSheet_im_ne_zero hu hb hw hT

  have hv : v ≠ 0 := by
    intro H
    exact hvi (by rw [H,Complex.zero_im])

  have huC : (u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have hbC : (b : ℂ)^2 =
      4*(u : ℂ)*(h : ℂ) := by
    exact_mod_cast hb2

  have hvdef :
      2*(u : ℂ)*v = (a : ℂ)-w+T := by
    change 2*(u : ℂ)*
      (((a : ℂ)-w+T)/(2*(u : ℂ))) = _
    field_simp [huC] <;> ring

  have hprod :
      (w-(a : ℂ)+T)*(2*(u : ℂ)*v) =
        4*(u : ℂ)*(h : ℂ) := by

    rw [hvdef]

    calc
      _ = T^2-(w-(a : ℂ))^2 := by ring
      _ = _ := by rw [hT,radicand,hbC]; ring

  have hother :
      w-(a : ℂ)+T = 2*(h : ℂ)/v := by

    apply (eq_div_iff hv).mpr
    apply (mul_left_cancel₀ huC)
    linear_combination (1/2 : ℂ)*hprod

  refine ⟨hvi,hv,?_,?_⟩
  · linear_combination
      (1/2 : ℂ)*hother + (1/2 : ℂ)*hvdef
  · linear_combination
      (1/2 : ℂ)*hother - (1/2 : ℂ)*hvdef

/-- Exact partial fractions. N is the common
Cauchy numerator; no division by N is used. -/
theorem tempoSzego_partial_fraction
    {a u h r s w ζ N : ℂ}
    (hr : r ≠ 0)
    (hζ : ζ = a-u/r+h*r)
    (hsw : s-w ≠ 0)
    (hsζ : s-ζ ≠ 0)
    (hwζ : w-ζ ≠ 0) :
    ((s-a-2*h*r)/(u+r*(s-a)-h*r^2))*
        (N/(s-w)) =
      (1/r)*(N/(s-w)) -
        ((u+h*r^2)/(r^2*(w-ζ)))*
          (N/(s-w)-N/(s-ζ)) := by

  have hden :
      u+r*(s-a)-h*r^2 = r*(s-ζ) := by
    rw [hζ]
    field_simp [hr] <;> ring

  have hnum :
      s-a-2*h*r = (s-ζ)-(u+h*r^2)/r := by
    rw [hζ]
    field_simp [hr] <;> ring

  rw [hden,hnum]
  field_simp [hr,hsw,hsζ,hwζ] <;> ring

end
end Nuttall.DeficitII
