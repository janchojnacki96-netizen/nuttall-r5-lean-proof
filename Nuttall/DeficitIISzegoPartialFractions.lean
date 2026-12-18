import Nuttall.DeficitICurvedCauchyAnalytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open scoped Interval

noncomputable section

/-- Exact partial fractions, with an arbitrary common
Cauchy numerator N. -/
theorem tempoSzego_partial_fraction_point
    {a u h r s w ζ N : ℂ}
    (hr : r ≠ 0)
    (hsw : s-w ≠ 0)
    (hsζ : s-ζ ≠ 0)
    (hwζ : w-ζ ≠ 0)
    (hζ : ζ = a-u/r+h*r) :
    ((s-a-2*h*r)/(u+r*(s-a)-h*r^2)) *
        (N/(s-w)) =
      (1/r)*(N/(s-w)) -
        ((u+h*r^2)/(r^2*(w-ζ))) *
          (N/(s-w)-N/(s-ζ)) := by

  have hD :
      u+r*(s-a)-h*r^2 = r*(s-ζ) := by
    rw [hζ]
    field_simp [hr] <;> ring

  have hnum :
      s-a-2*h*r =
        (s-ζ)-(u+h*r^2)/r := by
    rw [hζ]
    field_simp [hr] <;> ring

  rw [hD,hnum]
  field_simp [hr,hsw,hsζ,hwζ] <;> ring

/-- Integrate the partial fractions on the actual
curved contour, using the existing Cauchy normalization.

Both target roots are the literal curvedRoot.
No sign is imposed on either by this theorem. -/
theorem tempoSzego_integrated_slope
    {a b M L : ℝ} {χ χ' : ℝ → ℝ}
    {u h r w ζ : ℂ}
    (hb : 0 < b)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a)
    (hr : r ≠ 0)
    (hwoff : w ∉ curvedCut b χ)
    (hζoff : ζ ∉ curvedCut b χ)
    (hwζ : w-ζ ≠ 0)
    (hζ : ζ = (a : ℂ)-u/r+h*r) :
    curvedRoot a b χ w *
      ((∫ y in (-b)..b,
        ((cartPoint (χ y) y-(a : ℂ)-2*h*r) /
          (u+r*(cartPoint (χ y) y-(a : ℂ))-h*r^2)) *
            curvedPlusDensity a b χ χ' w y) /
        (2*(Real.pi : ℂ)*I)) =
      1/(2*r) -
        ((u+h*r^2)/(2*r^2*(w-ζ))) *
          (1-curvedRoot a b χ w /
            curvedRoot a b χ ζ) := by

  let S (y : ℝ) := cartPoint (χ y) y
  let P (x : ℂ) := curvedPlusDensity a b χ χ' x
  let N := curvedCauchyNumerator a b χ χ'
  let k := (u+h*r^2)/(r^2*(w-ζ))
  let T := curvedRoot a b χ w
  let Tζ := curvedRoot a b χ ζ
  let c : ℂ := 2*(Real.pi : ℂ)*I

  have hχin :
      ∀ y ∈ Ioo (-b) b, a < χ y :=
    fun y hy => (hχ y hy).1

  have hiw : IntervalIntegrable (P w) volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt
      hb hcont hχin hc hL hwoff).1

  have hiζ : IntervalIntegrable (P ζ) volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt
      hb hcont hχin hc hL hζoff).1

  have hP (x : ℂ) (y : ℝ) :
      P x y = N y/(S y-x) := by
    simp only [P,N,S,curvedPlusDensity,
      curvedCauchyNumerator,div_eq_mul_inv,
      mul_inv_rev]
    ring

  have hpoint (y : ℝ)
      (hy : y ∈ Ioo (-b) b) :
      ((S y-(a : ℂ)-2*h*r) /
        (u+r*(S y-(a : ℂ))-h*r^2)) * P w y =
      (1/r)*P w y-k*(P w y-P ζ y) := by

    have hs : S y ∈ curvedCut b χ := by
      change
        (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
          (cartPoint (χ y) y).re =
            χ (cartPoint (χ y) y).im
      rw [cartPoint_im,cartPoint_re]
      exact ⟨⟨hy.1.le,hy.2.le⟩,rfl⟩

    have hsw : S y-w ≠ 0 :=
      sub_ne_zero.mpr
        (fun H => hwoff (H ▸ hs))

    have hsζ : S y-ζ ≠ 0 :=
      sub_ne_zero.mpr
        (fun H => hζoff (H ▸ hs))

    rw [hP w y,hP ζ y]
    exact tempoSzego_partial_fraction_point
      hr hsw hsζ hwζ hζ

  have hi1 :
      IntervalIntegrable
        (fun y => (1/r)*P w y)
        volume (-b) b :=
    hiw.const_mul _

  have hi2 :
      IntervalIntegrable
        (fun y => k*(P w y-P ζ y))
        volume (-b) b :=
    (hiw.sub hiζ).const_mul _

  have hInt :
      (∫ y in (-b)..b,
        ((S y-(a : ℂ)-2*h*r) /
          (u+r*(S y-(a : ℂ))-h*r^2)) * P w y) =
      (1/r)*(∫ y in (-b)..b,P w y) -
        k*((∫ y in (-b)..b,P w y) -
          (∫ y in (-b)..b,P ζ y)) := by

    calc
      _ = ∫ y in (-b)..b,
          (1/r)*P w y-k*(P w y-P ζ y) :=
        intervalIntegral.integral_congr_Ioo_of_le
          (by linarith) hpoint
      _ = _ := by
        simp only [intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hiw hiζ]

  -- The lower endpoint belongs to the same cut.
  have htip : cartPoint a (-b) ∈ curvedCut b χ := by
    change
      (cartPoint a (-b)).im ∈ Icc (-b) b ∧
        (cartPoint a (-b)).re =
          χ (cartPoint a (-b)).im
    rw [cartPoint_im,cartPoint_re]
    exact ⟨⟨le_rfl,by linarith⟩,hleft.symm⟩

  have hT : T ≠ 0 :=
    curvedRoot_ne_zero
      (fun H => hwoff (H.symm ▸ htip))

  have hTζ : Tζ ≠ 0 :=
    curvedRoot_ne_zero
      (fun H => hζoff (H.symm ▸ htip))

  have hC :=
    curvedCauchyIntegral_eq_curvedRoot_inv
      hb hχ hd hc hcont hL hleft hright

  have hCw :
      curvedCauchyIntegral a b χ χ' w =
        (2*T)⁻¹ :=
    hC hwoff

  have hCζ :
      curvedCauchyIntegral a b χ χ' ζ =
        (2*Tζ)⁻¹ :=
    hC hζoff

  change
    T * ((∫ y in (-b)..b,
      ((S y-(a : ℂ)-2*h*r) /
        (u+r*(S y-(a : ℂ))-h*r^2)) * P w y)/c)
      =
    1/(2*r) -
      ((u+h*r^2)/(2*r^2*(w-ζ)))*(1-T/Tζ)

  calc
    _ = T*((1/r)*curvedCauchyIntegral a b χ χ' w -
          k*(curvedCauchyIntegral a b χ χ' w -
            curvedCauchyIntegral a b χ χ' ζ)) := by
      rw [hInt]
      unfold curvedCauchyIntegral
      dsimp only [P,c]
      ring
    _ = _ := by
      rw [hCw,hCζ]
      dsimp only [k]
      field_simp [hr,hwζ,hT,hTζ] <;> ring

end

end Nuttall.DeficitII
