import Nuttall.DeficitISzegoRegularizedTrace
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace

open scoped Interval Topology

noncomputable section

def tempoSzegoDen
    (a u h r : ℝ) (s : ℂ) : ℂ :=
  (u : ℂ) + (r : ℂ) * (s - (a : ℂ)) -
    (h : ℂ) * (r : ℂ) ^ 2

def tempoSzegoSlope
    (a u h r : ℝ) (s : ℂ) : ℂ :=
  (s - (a : ℂ) - 2 * (h : ℂ) * (r : ℂ)) /
    tempoSzegoDen a u h r s

/-- Literal differentiation of the homotopy
weight, with uniform clearance explicitly exposed. -/
theorem tempoSzego_logIntegral_hasDerivAt
    (S P : ℝ → ℂ)
    {a u h b r δ C : ℝ}
    (hb : 0 < b)
    (hδ : 0 < δ)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (hS : ContinuousOn S (Icc (-b) b))
    (hP : IntervalIntegrable P volume (-b) b)
    (hclear : ∀ x ∈ Ioo (-δ) (1 + δ),
      ∀ y ∈ Icc (-b) b,
        tempoSzegoDen a u h x (S y) ∈ slitPlane)
    (hbound : ∀ x ∈ Ioo (-δ) (1 + δ),
      ∀ y ∈ Icc (-b) b,
        ‖tempoSzegoSlope a u h x (S y)‖ ≤ C) :
    HasDerivAt
      (fun x : ℝ =>
        ∫ y in (-b)..b,
          Complex.log (tempoSzegoDen a u h x (S y)) *
            P y)
      (∫ y in (-b)..b,
        tempoSzegoSlope a u h r (S y) * P y) r := by

  let U := Ioo (-δ) (1 + δ)

  have hrU : r ∈ U := by
    exact ⟨by linarith [hr.1],
      by linarith [hr.2]⟩

  have hU : U ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds hrU

  have hab : -b ≤ b := by linarith

  have hsub : uIoc (-b) b ⊆ Icc (-b) b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self

  have hDen (x : ℝ) :
      ContinuousOn
        (fun y => tempoSzegoDen a u h x (S y))
        (Icc (-b) b) := by
    unfold tempoSzegoDen
    exact
      (continuousOn_const.add
        (continuousOn_const.mul
          (hS.sub continuousOn_const))).sub
            continuousOn_const

  have hLog (x : ℝ) (hx : x ∈ U) :
      ContinuousOn
        (fun y =>
          Complex.log (tempoSzegoDen a u h x (S y)))
        (Icc (-b) b) := by

    have hl : ContinuousOn Complex.log slitPlane :=
      fun z hz =>
        (Complex.differentiableAt_log hz).continuousAt.continuousWithinAt

    exact hl.comp (hDen x)
      (fun y hy => hclear x hx y hy)

  have hSlope (x : ℝ) (hx : x ∈ U) :
      ContinuousOn
        (fun y => tempoSzegoSlope a u h x (S y))
        (Icc (-b) b) := by

    unfold tempoSzegoSlope

    exact
      ((hS.sub continuousOn_const).sub continuousOn_const).div (hDen x)
          (fun y hy =>
            Complex.slitPlane_ne_zero
              (hclear x hx y hy))

  have hFi (x : ℝ) (hx : x ∈ U) :
      IntervalIntegrable
        (fun y =>
          Complex.log (tempoSzegoDen a u h x (S y)) *
            P y)
        volume (-b) b :=
    hP.continuousOn_mul
      (by simpa only [uIcc_of_le hab] using hLog x hx)

  have hDi (x : ℝ) (hx : x ∈ U) :
      IntervalIntegrable
        (fun y => tempoSzegoSlope a u h x (S y) * P y)
        volume (-b) b :=
    hP.continuousOn_mul
      (by simpa only [uIcc_of_le hab] using hSlope x hx)

  have hdiff (x : ℝ) (hx : x ∈ U)
      (y : ℝ) (hy : y ∈ Icc (-b) b) :
      HasDerivAt
        (fun t : ℝ =>
          Complex.log (tempoSzegoDen a u h t (S y)) *
            P y)
        (tempoSzegoSlope a u h x (S y) * P y) x := by

    have hc :
        HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp

    have hd :
        HasDerivAt
          (fun t : ℝ => tempoSzegoDen a u h t (S y))
          (S y - (a : ℂ) -
            2 * (h : ℂ) * (x : ℂ)) x := by

      convert
        ((hc.mul_const (S y - (a : ℂ))).const_add
          (u : ℂ)).sub
            ((hc.pow 2).const_mul (h : ℂ))
        using 1 <;> try ring
      funext t
      change (u : ℂ) + (t : ℂ) * (S y - (a : ℂ)) - (h : ℂ) * (t : ℂ)^2 = _
      simp only [Pi.sub_apply, Pi.pow_apply] <;> ring

    exact
      (hd.clog_real
        (hclear x hx y hy)).mul_const (P y)

  have hUm : ∀ᶠ x in 𝓝 r, x ∈ U := hU
  have H :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := -b) (b := b) (μ := volume)
      (F := fun x y =>
        Complex.log (tempoSzegoDen a u h x (S y)) * P y)
      (F' := fun x y =>
        tempoSzegoSlope a u h x (S y) * P y)
      (bound := fun y => C * ‖P y‖)
      hU
      (hUm.mono fun x hx =>
        (intervalIntegrable_iff.mp
          (hFi x hx)).aestronglyMeasurable)
      (hFi r hrU)
      ((intervalIntegrable_iff.mp
        (hDi r hrU)).aestronglyMeasurable)
      (Eventually.of_forall fun y hy x hx => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (hbound x hx y (hsub hy))
          (norm_nonneg _))
      (hP.norm.const_mul C)
      (Eventually.of_forall fun y hy x hx =>
        hdiff x hx y (hsub hy))

  exact H.2

/-- Exact reduction of the differentiated
Cauchy expression to the selected sheet. -/
theorem tempoSzego_homotopy_slope_reduce
    {u h a r w v T ζ Tζ : ℂ}
    (hr : r ≠ 0)
    (hv : v ≠ 0)
    (hgap : w - ζ ≠ 0)
    (hden : 1 - r * v ≠ 0)
    (hTζ : Tζ ≠ 0)
    (hw : w = a - u * v + h / v)
    (hT : T = u * v + h / v)
    (hζ : ζ = a - u / r + h * r)
    (hleft : Tζ = -(u / r + h * r)) :
    1 / (2 * r) -
      (u + h * r ^ 2) /
        (2 * r ^ 2 * (w - ζ)) *
        (1 - T / Tζ) =
      -v / (1 - r * v) := by

  have hrel :
      (T - Tζ) * (1 - r * v) =
        (1 + r * v) * (w - ζ) := by
    rw [hT, hleft, hw, hζ]
    field_simp [hr, hv] <;> ring

  have hk :
      (u + h * r ^ 2) =
        -r * Tζ := by
    rw [hleft]
    field_simp [hr] <;> ring

  have hrel' :
      T - Tζ =
        ((1 + r * v) * (w - ζ)) /
          (1 - r * v) :=
    (eq_div_iff hden).mpr hrel

  calc
    _ = 1 / (2 * r) -
        (T - Tζ) / (2 * r * (w - ζ)) := by
      rw [hk]
      field_simp [hr, hgap, hTζ] <;> ring
    _ = _ := by
      rw [hrel']
      field_simp [hr, hgap, hden] <;> ring

/-- Recover the literal limiting-weight Szego
function once the unit-log homotopy is evaluated. -/
theorem tempoSzego_literal_from_unit_log
    (a b u : ℝ) (χ χ' : ℝ → ℝ)
    (w v : ℂ)
    (hlog :
      szegoExponent a b χ χ' Complex.log w =
        Complex.log (u : ℂ) / 2 +
          Complex.log (1 - v)) :
    szegoFunction a b χ χ'
      (fun s => (7 / 4 : ℂ) * Complex.log s) w =
        Complex.exp
          ((7 / 8 : ℂ) * Complex.log (u : ℂ) +
            (7 / 4 : ℂ) * Complex.log (1 - v)) := by

  have he :
      szegoExponent a b χ χ'
        (fun s => (7 / 4 : ℂ) * Complex.log s) w =
      (7 / 4 : ℂ) *
        szegoExponent a b χ χ' Complex.log w := by

    unfold szegoExponent
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring

  rw [szegoFunction, he, hlog]
  congr 1
  ring

end

end Nuttall.DeficitII
