import Nuttall.DeficitIIFirstModeSzegoReplacement
import Nuttall.DeficitIILiteralMixedKernel
import Nuttall.DeficitIPhysicalExteriorRootReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open scoped Matrix ComplexConjugate

noncomputable section

/-- First column of the actual outer model,
with its original Szego normalization. -/
def c55OuterColumn
    (a b : ℝ)
    (χ : ℝ → ℝ)
    (g : ℂ → ℂ)
    (w : ℂ) : Fin 2 → ℂ :=
  fun i =>
    outerModel
      (szegoInfinity a b χ (deriv χ) g)
      (curvedGamma a b χ w)
      (szegoFunction a b χ (deriv χ) g w)
      i 0

/-- The infinity gauge cancels EXACTLY.
The order of the two columns is retained. -/
theorem c55_outer_pair_det
    (di gp gm dp dm : ℂ)

    (hi : di ≠ 0)
    (hgp : gp ≠ 0)
    (hgm : gm ≠ 0)
    (hdp : dp ≠ 0)
    (hdm : dm ≠ 0) :

    cdColumnDet
      (fun i => outerModel di gp dp i 0)
      (fun i => outerModel di gm dm i 0) =

      (I/2)*(gm/gp-gp/gm)/(dp*dm) := by

  simp [
    cdColumnDet,outerModel,outer0,
    outerBasis,outerBasisInv,
    gaugeInv,Nuttall.DeficitI.JumpAlgebra.gauge,
    Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hi,hgp,hgm,hdp,hdm] <;>
    ring

/-- Literal numerator for an arbitrary
Szego weight on the SAME curved cut. -/
theorem c55_literal_outer_det
    (a b : ℝ)
    (χ : ℝ → ℝ)
    (g : ℂ → ℂ)
    (w v : ℂ) :

    cdColumnDet
      (c55OuterColumn a b χ g w)
      (c55OuterColumn a b χ g v) =

      (I/2)*
        (curvedGamma a b χ v /
          curvedGamma a b χ w -
         curvedGamma a b χ w /
          curvedGamma a b χ v) /

        (szegoFunction a b χ (deriv χ) g w *
         szegoFunction a b χ (deriv χ) g v) := by

  unfold c55OuterColumn

  exact c55_outer_pair_det
    (szegoInfinity a b χ (deriv χ) g)
    (curvedGamma a b χ w)
    (curvedGamma a b χ v)
    (szegoFunction a b χ (deriv χ) g w)
    (szegoFunction a b χ (deriv χ) g v)

    (szegoInfinity_ne_zero _ _ _ _ _)
    (curvedGamma_ne_zero _ _ _ _)
    (curvedGamma_ne_zero _ _ _ _)
    (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)

/-- C54 -> the actual outer numerator.

Same saddle, same conjugate saddle,
same curved root, same exact denominator.

This controls ONLY D_d -> D_0.
It does not assume U1 = N1. -/
theorem c55_literal_numerator_replacement
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)
    (δ L r : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hδ : 0 < δ)
    (hL : 0 ≤ L)
    (hr : 0 < r)

    (hlarge :
      144 ≤ 4*(q:ℝ)*e*δ)

    (hcont :
      ContinuousOn χ (Icc (-S.b) S.b))

    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    (hc :
      ContinuousOn (deriv χ)
        (Ioo (-S.b) S.b))

    (hder : ∀ y ∈ Ioo (-S.b) S.b,
      |deriv χ y| ≤ L)

    (hsource : ∀ y ∈ Icc (-S.b) S.b,
      δ ≤ ‖cartPoint (χ y) y‖ ∧
      -‖cartPoint (χ y) y‖/2 ≤ χ y) :

    let w := c18W S.a S.b z
    let d := 4*(q:ℝ)*e

    let g₀ := fun v : ℂ =>
      (7/4:ℂ)*Complex.log v

    let Ed :=
      szegoExponent S.a S.b χ (deriv χ)
        (firstModeLog d)

    let E₀ :=
      szegoExponent S.a S.b χ (deriv χ)
        g₀

    let Δ :=
      (Ed w-E₀ w)+
        (Ed (conj w)-E₀ (conj w))

    let A :=
      ‖curvedRoot S.a S.b χ w‖ *
        (55*(L+1)/(d*δ*r))

    let Nd :=
      cdColumnDet
        (c55OuterColumn S.a S.b χ
          (firstModeLog d) w)
        (c55OuterColumn S.a S.b χ
          (firstModeLog d) (conj w))

    let N₀ :=
      cdColumnDet
        (c55OuterColumn S.a S.b χ g₀ w)
        (c55OuterColumn S.a S.b χ g₀ (conj w))

    let den := conj w-w

    S.b+r ≤ w.im →
    2*A ≤ 1 →

    Nd = N₀*Complex.exp (-Δ) ∧

    ‖Nd-N₀‖ ≤ 4*A*‖N₀‖ ∧

    ‖Nd/den-N₀/den‖ ≤
      4*A*‖N₀/den‖ := by

  intro w d g₀ Ed E₀ Δ A
    Nd N₀ den hgap hsmall

  have hd : 0 < d := by
    unfold d
    positivity

  have hw : S.b < w.im := by
    linarith only [hgap,hr]

  have hAbsGap : S.b+r ≤ |w.im| :=
    hgap.trans (le_abs_self _)

  -- C54 at the actual upper saddle.
  have hUp :
      ‖Ed w-E₀ w‖ ≤ A :=
    c54_szegoExponent_error
      (w := w)
      S.b_pos hd hδ hL hr hlarge
      hcont hχ hc hder hsource hAbsGap

  -- C54 at its exact conjugate.
  have hLow :
      ‖Ed (conj w)-E₀ (conj w)‖ ≤ A := by

    have H :=
      c54_szegoExponent_error
        (w := conj w)
        S.b_pos hd hδ hL hr hlarge
        hcont hχ hc hder hsource
        (by simpa only [
          Complex.conj_im,abs_neg]
          using hAbsGap)

    rw [curvedRoot_upper_exterior_reflection
      S.b_pos hw,Complex.norm_conj] at H

    exact H

  have hΔ : ‖Δ‖ ≤ 2*A := by
    unfold Δ
    exact (norm_add_le _ _).trans
      ((add_le_add hUp hLow).trans_eq
        (by ring))

  -- Same algebraic numerator in BOTH models.
  let J :=
    (I/2)*
      (curvedGamma S.a S.b χ (conj w) /
        curvedGamma S.a S.b χ w -
       curvedGamma S.a S.b χ w /
        curvedGamma S.a S.b χ (conj w))

  have hdExact :
      Nd = J /
        Complex.exp (Ed w+Ed (conj w)) := by

    unfold Nd

    rw [c55_literal_outer_det]

    change
      J/(Complex.exp (Ed w) *
        Complex.exp (Ed (conj w))) = _

    rw [← Complex.exp_add]

  have h₀Exact :
      N₀ = J /
        Complex.exp (E₀ w+E₀ (conj w)) := by

    unfold N₀

    rw [c55_literal_outer_det]

    change
      J/(Complex.exp (E₀ w) *
        Complex.exp (E₀ (conj w))) = _

    rw [← Complex.exp_add]

  -- Exact two-point Szego ratio.
  -- No difference of infinity constants.
  have hRatio :
      Nd = N₀*Complex.exp (-Δ) := by

    rw [hdExact,h₀Exact]

    rw [show
      Ed w+Ed (conj w) =
        E₀ w+E₀ (conj w)+Δ by
          unfold Δ
          ring,
      Complex.exp_add]

    simp only [
      div_eq_mul_inv,mul_inv_rev,
      Complex.exp_neg]

    ring

  have hExp :
      ‖Complex.exp (-Δ)-1‖ ≤ 4*A := by

    have H :
        ‖-Δ‖ ≤ 1 := by
      rw [norm_neg]
      exact hΔ.trans hsmall

    calc
      _ ≤ 2*‖-Δ‖ :=
        Complex.norm_exp_sub_one_le H

      _ ≤ 2*(2*A) := by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left
          hΔ (by norm_num)

      _ = _ := by ring

  have hNumerator :
      ‖Nd-N₀‖ ≤ 4*A*‖N₀‖ := by

    rw [hRatio,
      show
        N₀*Complex.exp (-Δ)-N₀ =
          N₀*(Complex.exp (-Δ)-1) by ring,
      norm_mul]

    calc
      _ ≤ ‖N₀‖*(4*A) :=
        mul_le_mul_of_nonneg_left
          hExp (norm_nonneg _)

      _ = _ := by ring

  refine ⟨hRatio,hNumerator,?_⟩

  -- Preserve the exact physical denominator.
  rw [hRatio,
    show
      N₀*Complex.exp (-Δ)/den-N₀/den =
        (N₀/den)*(Complex.exp (-Δ)-1) by ring,
    norm_mul]

  exact
    (mul_le_mul_of_nonneg_left
      hExp (norm_nonneg _)).trans_eq
      (by ring)

end
end Nuttall.DeficitII
