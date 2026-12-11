import Nuttall.DeficitIMellinActualExteriorRow
import Nuttall.DeficitID8RowNorm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Lattice

/-! The final contradiction after the homogeneous D9 vanishing
uses the very same kernel polynomial and physical exterior row.
Only agreement with that exterior row on an eventual real tail
is a premise. No new decay, jump or contour estimate is needed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.HomogeneousRow
open scoped Topology Matrix

set_option autoImplicit false

/-- The literal physical inverse outer factor is algebraically
invertible: all three gauges are nonzero by their defining formulas. -/
theorem d10_physicalMellinOuterModelInv_det_ne_zero
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    (physicalMellinOuterModelInv a b d χ w).det ≠ 0 := by
  let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
  let γ := curvedGamma a b χ w
  let Dw := szegoFunction a b χ (deriv χ) (weightLog d) w
  have hDinf : Dinf ≠ 0 := szegoInfinity_ne_zero _ _ _ _ _
  have hγ : γ ≠ 0 := curvedGamma_ne_zero _ _ _ _
  have hD : Dw ≠ 0 := Complex.exp_ne_zero _
  have hInv := (outerModel_inverse Dinf γ Dw hDinf hγ hD).2
  have hDet := congrArg (Matrix.det : Matrix (Fin 2) (Fin 2) ℂ → ℂ) hInv
  rw [Matrix.det_mul, Matrix.det_one] at hDet
  intro hzero
  change (outerModelInv Dinf γ Dw).det = 0 at hzero
  rw [hzero, zero_mul] at hDet
  exact zero_ne_one hDet

/-- Vanishing of the same two exterior coordinates forces the
evaluated kernel polynomial to vanish at that very point. -/
theorem d10_actualExteriorRow_zero_imp_kernelPolynomial_eval_zero
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    {c : Fin p → ℂ} {ell w : ℂ}
    (hZero : physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w = (0, 0)) :
    (kernelPolynomial c).eval w = 0 := by
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let N := physicalMellinOuterModelInv a b d χ w
  have hN : N.det ≠ 0 := d10_physicalMellinOuterModelInv_det_ne_zero a b d χ w
  have h0 := congrArg Prod.fst hZero
  have h1 := congrArg Prod.snd hZero
  change U.1*N 0 0 + U.2*N 1 0 = 0 at h0
  change U.1*N 0 1 + U.2*N 1 1 = 0 at h1
  have hU : U.1 * N.det = 0 := by
    calc
      _ = (U.1*N 0 0 + U.2*N 1 0)*N 1 1 -
          (U.1*N 0 1 + U.2*N 1 1)*N 1 0 := by rw [Matrix.det_fin_two]; ring
      _ = 0 := by simp only [h0, h1, zero_mul, sub_zero]
  have hU0 := (mul_eq_zero.mp hU).resolve_right hN
  change (kernelPolynomial c).eval w /
      physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w = 0 at hU0
  have hExp : physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w ≠ 0 :=
    Complex.exp_ne_zero _
  exact (div_eq_zero_iff.mp hU0).resolve_right hExp

/-- A nonzero coefficient vector leaves a nonzero evaluation at
all sufficiently large positive real abscissae; choose the point
beyond the largest real part of any complex root. -/
theorem d10_kernelPolynomial_eval_real_eventually_ne_zero
    {p : ℕ} {c : Fin p → ℂ} (hc : c ≠ 0) :
    ∀ᶠ x : ℝ in atTop, (kernelPolynomial c).eval (x : ℂ) ≠ 0 := by
  have hP : kernelPolynomial c ≠ 0 := by
    intro hP
    apply hc
    funext i
    have H := kernelPolynomial_coeff c i
    rw [hP, Polynomial.coeff_zero] at H
    exact H.symm
  let K : Set ℂ := {z | Polynomial.IsRoot (kernelPolynomial c) z}
  have hK : K.Finite := Polynomial.finite_setOfPred_isRoot hP
  obtain ⟨B, hB⟩ := (hK.image Complex.re).bddAbove
  filter_upwards [eventually_gt_atTop B] with x hx
  intro h
  have hKx : (x : ℂ) ∈ K := h
  have hxB : x ∈ Complex.re '' K := ⟨(x : ℂ), hKx, Complex.ofReal_re x⟩
  exact (not_le_of_gt hx) (hB hxB)

/-- Terminal D10 contradiction for the literal D9 output. In
particular the statement does not identify an arbitrary H with an
exterior branch, nor replace its coefficient vector. That exact
real-tail agreement is retained as a separate premise. -/
theorem d10_false_of_d9_vanishing_and_actualExterior_real_tail
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    {c : Fin p → ℂ} {ell : ℂ} {Sasm : Set ℂ} {H : ℂ → D8Row}
    (hc : c ≠ 0) (hD9 : ∀ w ∉ Sasm, H w = 0)
    (hExterior : ∀ᶠ x : ℝ in atTop,
      let w := (x : ℂ)
      w ∉ Sasm ∧ ((H w).ofLp 0, (H w).ofLp 1) =
        physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w) :
    False := by
  obtain ⟨x, hx, hP⟩ := (hExterior.and (d10_kernelPolynomial_eval_real_eventually_ne_zero hc)).exists
  change (x : ℂ) ∉ Sasm ∧ ((H (x : ℂ)).ofLp 0, (H (x : ℂ)).ofLp 1) =
    physicalMellinExteriorRow q p a b u h R lam d ε χ c ell (x : ℂ) at hx
  have hZero : physicalMellinExteriorRow q p a b u h R lam d ε χ c ell (x : ℂ) = (0, 0) :=
    hx.2.symm.trans (by simp [hD9 _ hx.1])
  exact hP (d10_actualExteriorRow_zero_imp_kernelPolynomial_eval_zero hZero)

end Nuttall.DeficitI
