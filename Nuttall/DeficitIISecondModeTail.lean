import Nuttall.DeficitIIDirichletDomain
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Filter
open Nuttall.DeficitI
open scoped BigOperators Topology

noncomputable section

set_option autoImplicit false

/-- Literal second theta mode. Recall that
    dirichletTerm uses zero-based indexing. -/
theorem secondMode_eq_tempo
    (q : ℕ) (ε : ℝ) (w : ℂ) :
    dirichletTerm 1
        (((4*(q:ℝ)*ε : ℝ) : ℂ)*w) =
      (((2:ℝ)^(-(1/2):ℝ) : ℝ) : ℂ) *
        Complex.exp
          (-((2*Real.log 2*(q:ℝ)*ε : ℝ):ℂ)*w) := by

  have hlog :
      Complex.log (2:ℂ) =
        (Real.log 2 : ℂ) := by
    simpa using
      (Complex.ofReal_log
        (x := (2:ℝ)) (by norm_num)).symm

  unfold dirichletTerm

  rw [show (((1+1:ℕ):ℂ)) = (2:ℂ) by norm_num]

  rw [Complex.ofReal_cpow
    (by norm_num : (0:ℝ) ≤ 2)]

  push_cast

  simp only [
    Complex.cpow_def_of_ne_zero
      (by norm_num : (2:ℂ) ≠ 0),
    hlog, ← Complex.exp_add]

  congr 1 <;> ring

/-- Public local norm identity. The analogous
    theorem in Part I is private. -/
private theorem dirichletTerm_norm_B8
    (n : ℕ) (z : ℂ) :
    ‖dirichletTerm n z‖ =
      ((n+1:ℕ):ℝ)^(-(1+z.re)/2) := by

  unfold dirichletTerm

  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos
      (by positivity)]

  congr 1

  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_re]

  simp

theorem secondMode_ne_zero
    (z : ℂ) :
    dirichletTerm 1 z ≠ 0 := by

  apply norm_pos_iff.mp

  rw [dirichletTerm_norm_B8]

  exact Real.rpow_pos_of_pos
    (by positivity) _

/-- Exact algebraic normalization of the tail
    by its nonzero second theta mode. -/
theorem tail_div_second_sub_one
    {d : ℝ} {w : ℂ}
    (hw : 1 < d*w.re) :
    dirichletTail d w /
        dirichletTerm 1 ((d:ℂ)*w)-1 =
      dirichletRest d w /
        dirichletTerm 1 ((d:ℂ)*w) := by

  rw [tail_eq_second_add_rest hw,
    add_div, div_self (secondMode_ne_zero _)]

  ring

/-- Exact modulus of an individual normalized
    mode n >= 3. -/
private theorem norm_normalized_dirichletTerm
    (n : ℕ) (z : ℂ) :
    ‖dirichletTerm (n+2) z /
        dirichletTerm 1 z‖ =
      (((n:ℝ)+3)/2)^(-(1+z.re)/2) := by

  rw [norm_div, dirichletTerm_norm_B8,
    dirichletTerm_norm_B8]

  rw [show (((n+2+1:ℕ):ℝ)) = (n:ℝ)+3 by
    push_cast
    ring]

  rw [show (((1+1:ℕ):ℝ)) = (2:ℝ) by
    norm_num]

  rw [Real.div_rpow
    (by positivity) (by norm_num)]

/-- Summable majorant starting at mode three. -/
private def relativeMajorant (n : ℕ) : ℝ :=
  1/((n:ℝ)+3)^2

private theorem relativeMajorant_summable :
    Summable relativeMajorant := by

  refine
    ((Real.summable_one_div_nat_add_rpow
      3 2).2 (by norm_num)).congr ?_

  intro n

  simp [relativeMajorant, Real.rpow_two,
    abs_of_nonneg
      (show 0 ≤ (n:ℝ)+3 by positivity)]

/-- Telescoping majorant for the square tail. -/
private theorem relativeMajorant_step
    (n : ℕ) :
    relativeMajorant n ≤
      1/((n:ℝ)+2)-1/((n:ℝ)+3) := by

  have h₂ : (n:ℝ)+2 ≠ 0 := by positivity
  have h₃ : (n:ℝ)+3 ≠ 0 := by positivity

  have H :
      1/((n:ℝ)+2)-1/((n:ℝ)+3) =
        1/(((n:ℝ)+2)*((n:ℝ)+3)) := by

    field_simp [h₂, h₃] <;> ring

  rw [relativeMajorant, H]

  exact one_div_le_one_div_of_le
    (by positivity)
    (by nlinarith only [
      show 0 ≤ (n:ℝ) from Nat.cast_nonneg n])

private theorem relativeMajorant_tsum_le_half :
    (∑' n : ℕ, relativeMajorant n) ≤ 1/2 := by

  have H (N : ℕ) :
      (∑ n ∈ Finset.range N,
        relativeMajorant n) ≤
          1/2-1/((N:ℝ)+2) := by

    induction N with

    | zero =>
        norm_num

    | succ N ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ,
          show (N:ℝ)+1+2 = (N:ℝ)+3 by ring]

        linarith only [
          ih, relativeMajorant_step N]

  exact le_of_tendsto
    relativeMajorant_summable.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n =>
      (H n).trans (sub_le_self _ (by positivity)))

/-- Pointwise normalized bound, with sigma
    equal to the real part of (1+z)/2. -/
private theorem normalized_term_majorized
    {z : ℂ}
    (hs : 2 ≤ (1+z.re)/2)
    (n : ℕ) :
    ‖dirichletTerm (n+2) z /
        dirichletTerm 1 z‖ ≤
      (4*(3/2:ℝ)^(2-(1+z.re)/2)) *
        relativeMajorant n := by

  let σ : ℝ := (1+z.re)/2
  let x : ℝ := (n:ℝ)+3
  let r : ℝ := x/2

  have hx : 0 < x := by
    unfold x
    positivity

  have hr : 0 < r := by
    unfold r
    positivity

  have hrlo : (3/2:ℝ) ≤ r := by
    dsimp [r, x]
    linarith only [
      show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]

  have hσ : 2 ≤ σ := hs

  have hex : -(1 + z.re) / 2 = -σ := by dsimp [σ]; ring
  rw [norm_normalized_dirichletTerm, hex]

  change
    r^(-σ) ≤
      (4*(3/2:ℝ)^(2-σ))*relativeMajorant n

  have hsplit :
      r^(-σ) =
        r^(2-σ)*r^(-2:ℝ) := by

    rw [← Real.rpow_add hr]
    congr 1 <;> ring

  have hbase :
      r^(-2:ℝ) =
        4*relativeMajorant n := by

    rw [Real.rpow_neg hr.le, Real.rpow_two]

    unfold r x relativeMajorant

    field_simp [
      show (n:ℝ)+3 ≠ 0 by positivity] <;> ring

  rw [hsplit, hbase]

  calc
    _ ≤
        (3/2:ℝ)^(2-σ) *
          (4*relativeMajorant n) :=

      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos
          (by norm_num) hrlo
          (by linarith only [hσ]))
        (by unfold relativeMajorant; positivity)

    _ = _ := by ring

/-- Relative error with the sharper power bound.

    The domain d*Re w >= 3 implies absolute
    convergence of all the Dirichlet series. -/
theorem dirichlet_relative_tail_power
    {d : ℝ} {w : ℂ}
    (hw : 3 ≤ d*w.re) :
    ‖dirichletTail d w /
        dirichletTerm 1 ((d:ℂ)*w)-1‖ ≤
      2*(3/2:ℝ)^(2-(1+d*w.re)/2) := by

  let z : ℂ := (d:ℂ)*w

  have hz : z.re = d*w.re := by
    simp [z, Complex.mul_re]

  have hs : 2 ≤ (1+z.re)/2 := by
    rw [hz]
    linarith only [hw]

  have hdom : 1 < d*w.re := by
    linarith only [hw]

  let A : ℝ :=
    4*(3/2:ℝ)^(2-(1+z.re)/2)

  have hA : 0 ≤ A := by
    unfold A
    positivity

  have hbound (n : ℕ) :
      ‖dirichletTerm (n+2) z /
        dirichletTerm 1 z‖ ≤
          A*relativeMajorant n :=
    normalized_term_majorized hs n

  have H :=
    tsum_of_norm_bounded
      (relativeMajorant_summable.mul_left A).hasSum
      hbound

  rw [tsum_mul_left] at H

  rw [tail_div_second_sub_one hdom]

  change
    ‖(∑' n : ℕ, dirichletTerm (n+2) z) /
        dirichletTerm 1 z‖ ≤ _

  rw [← tsum_div_const]

  calc
    _ ≤ A*(∑' n : ℕ, relativeMajorant n) :=
      H

    _ ≤ A*(1/2) :=
      mul_le_mul_of_nonneg_left
        relativeMajorant_tsum_le_half hA

    _ = _ := by
      unfold A
      rw [hz]
      ring

/-- Exponential version of the relative
    remainder estimate, with an explicit
    constant independent of Im w. -/
theorem dirichlet_relative_tail_exp
    {d : ℝ} {w : ℂ}
    (hw : 3 ≤ d*w.re) :
    ‖dirichletTail d w /
        dirichletTerm 1 ((d:ℂ)*w)-1‖ ≤
      5*Real.exp
        (-(d*w.re/2)*Real.log (3/2)) := by

  have hpow :
      (3/2:ℝ)^(2-(1+d*w.re)/2) ≤
        (3/2:ℝ)^(2+(-(d*w.re/2))) :=

    Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by linarith)

  calc
    _ ≤
        2*(3/2:ℝ)^(2-(1+d*w.re)/2) :=
      dirichlet_relative_tail_power hw

    _ ≤
        2*(3/2:ℝ)^(2+(-(d*w.re/2))) :=
      mul_le_mul_of_nonneg_left
        hpow (by norm_num)

    _ =
        (9/2:ℝ)*Real.exp
          (-(d*w.re/2)*Real.log (3/2)) := by

      rw [Real.rpow_add
        (by norm_num : (0:ℝ) < 3/2),
        Real.rpow_two,
        Real.rpow_def_of_pos
          (by norm_num : (0:ℝ) < 3/2)]

      rw [show
        Real.log (3/2)*(-(d*w.re/2)) =
          -(d*w.re/2)*Real.log (3/2) by ring]

      ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (by norm_num) (Real.exp_pos _).le

/-- Tempo equation (11), with the exact
    second-mode normalization and explicit
    error bound.

    This is pointwise and hence uniform on
    any contour satisfying Re w >= xstar. -/
theorem correction_relative_tail_bound
    {q : ℕ}
    {ε c xstar : ℝ} {w : ℂ}
    (he : 0 ≤ ε)
    (hx : c*ε^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hlarge : 3 ≤ 4*(q:ℝ)*c*ε^4) :
    ‖dirichletTail (4*(q:ℝ)*ε) w /
        ((((2:ℝ)^(-(1/2):ℝ):ℝ):ℂ) *
          Complex.exp
            (-((2*Real.log 2*(q:ℝ)*ε:ℝ):ℂ)*w))
          -1‖ ≤
      5*Real.exp
        (-2*c*Real.log (3/2)*(q:ℝ)*ε^4) := by

  let d : ℝ := 4*(q:ℝ)*ε

  have hclear :
      4*(q:ℝ)*c*ε^4 ≤ d*w.re :=
    scaled_clearance_of_saddle_lower he hx hw

  have hdom : 3 ≤ d*w.re :=
    hlarge.trans hclear

  have H := dirichlet_relative_tail_exp hdom

  have hlog : 0 < Real.log (3/2) :=
    Real.log_pos (by norm_num)

  have hexp :
      -(d*w.re/2)*Real.log (3/2) ≤
        -2*c*Real.log (3/2)*(q:ℝ)*ε^4 := by

    have H₁ :=
      mul_le_mul_of_nonneg_right
        hclear hlog.le

    nlinarith only [H₁]

  change
    ‖dirichletTail d w /
        dirichletTerm 1 ((d:ℂ)*w)-1‖ ≤
      5*Real.exp
        (-(d*w.re/2)*Real.log (3/2)) at H

  have hfinal :=
    H.trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hexp)
        (by norm_num))

  dsimp only [d] at hfinal

  rw [secondMode_eq_tempo] at hfinal

  exact hfinal

end
end Nuttall.DeficitII
