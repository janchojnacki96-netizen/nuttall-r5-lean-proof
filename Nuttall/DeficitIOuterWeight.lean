import Nuttall.LimitTwoGammaSectorShift
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

namespace Nuttall.DeficitI.OuterWeight

noncomputable section

private def tailMajorant (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 2)^2

private theorem tailMajorant_summable :
    Summable tailMajorant := by
  refine ((Real.summable_one_div_nat_add_rpow
    2 2).2 (by norm_num)).congr ?_
  intro n
  simp [tailMajorant, Real.rpow_two,
    abs_of_nonneg (show 0 ≤ (n : ℝ) + 2 by
      positivity)]

private theorem tailMajorant_step (n : ℕ) :
    tailMajorant n ≤
      1 / ((n : ℝ) + 1) -
      1 / ((n : ℝ) + 2) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have H :
      1 / ((n : ℝ) + 1) -
        1 / ((n : ℝ) + 2) =
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp [h1, h2] <;> ring
  rw [tailMajorant, H]
  exact one_div_le_one_div_of_le
    (by positivity)
    (by nlinarith [(show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)])

private theorem tailMajorant_tsum_le_one :
    (∑' n : ℕ, tailMajorant n) ≤ 1 := by
  have H (N : ℕ) :
      (∑ n ∈ Finset.range N, tailMajorant n) ≤
        1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ,
        show (N : ℝ) + 1 + 1 =
          (N : ℝ) + 2 by ring]
      linarith [tailMajorant_step N]
  exact le_of_tendsto
    tailMajorant_summable.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n =>
      (H n).trans (sub_le_self _ (by positivity)))

/-- Full Dirichlet series, with no truncation
of the theta modes. -/
theorem zeta_tail_bound {s : ℂ}
    (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤
      (2 : ℝ) ^ (2 - s.re) := by
  have hs1 : 1 < s.re := by linarith

  have hsum : Summable
      (fun n : ℕ => 1 / ((n : ℂ) + 1)^s) := by
    have H : Summable
        (fun n : ℕ => 1 / (n : ℂ)^s) :=
      Complex.summable_one_div_nat_cpow.mpr hs1
    simpa [Nat.cast_add] using
      (summable_nat_add_iff 1).2 H

  have hseries :
      riemannZeta s - 1 =
        ∑' n : ℕ, 1 / ((n : ℂ) + 2)^s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1,
      hsum.tsum_eq_zero_add]
    simp [Nat.cast_add, add_assoc, show (1+1:ℂ)=2 by norm_num]

  have hbound (n : ℕ) :
      ‖(1 : ℂ) / ((n : ℂ) + 2)^s‖ ≤
        (2 : ℝ) ^ (2 - s.re) *
          tailMajorant n := by
    let x : ℝ := (n : ℝ) + 2
    have hx : 0 < x := by
      dsimp [x]
      positivity
    have hx2 : 2 ≤ x := by
      dsimp [x]
      linarith [(show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
    have hcast : (x : ℂ) = (n : ℂ) + 2 := by
      simp [x]

    rw [← hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]

    have h1 : 1 / x^s.re = x^(-s.re) := by
      rw [Real.rpow_neg hx.le, one_div]
    have h2 :
        x^(-s.re) =
          x^(2 - s.re) * x^(-2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1 <;> ring
    have h3 :
        x^(-2 : ℝ) = tailMajorant n := by
      rw [Real.rpow_neg hx.le, Real.rpow_two]
      simp [tailMajorant, x, one_div]

    rw [h1, h2, h3]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos
        (by norm_num) hx2 (by linarith))
      (by unfold tailMajorant; positivity)

  have H := tsum_of_norm_bounded
    (tailMajorant_summable.mul_left
      ((2 : ℝ) ^ (2 - s.re))).hasSum hbound

  rw [tsum_mul_left] at H
  rw [hseries]
  exact H.trans (by
    simpa using mul_le_mul_of_nonneg_left
      tailMajorant_tsum_le_one
      (show 0 ≤ (2 : ℝ) ^ (2 - s.re) by
        positivity))

/-- Exact normalized Gamma ratio in §4.
The denominator uses the principal logarithm
of v, not a logarithm of Gamma. -/
def gammaRatio (v : ℂ) : ℂ :=
  Complex.Gamma (v + ((5 / 4 : ℝ) : ℂ)) /
    ((Real.sqrt (2 * Real.pi) : ℂ) *
      Complex.exp
        ((v + ((5 / 4 : ℝ) : ℂ) - 1/2) *
          Complex.log v - v))

theorem gammaRatio_error {v : ℂ}
    (hv : 0 ≤ v.re)
    (hlarge : 8 ≤ ‖v‖) :
    ‖gammaRatio v - 1‖ ≤ 16 / ‖v‖ := by
  have hv0 : v ≠ 0 := by
    intro H
    subst v
    norm_num at hlarge

  obtain ⟨hGamma, herror⟩ :=
    Nuttall.LimitTwo.Gamma_pos_shift_eq_sectorStirling
      (w := v) (η := (1/2 : ℝ)) (s := (5/4 : ℝ))
      (by norm_num) (by norm_num)
      (by norm_num <;> exact hv)
      hv0 (by norm_num)
      (le_trans (by norm_num) hlarge)

  let E :=
    Nuttall.LimitTwo.gammaSectorStirlingShiftRemainder
      v (5/4)

  have hE : ‖E‖ ≤ 8 / ‖v‖ :=
    herror.trans
      (div_le_div_of_nonneg_right
        (by norm_num) (norm_nonneg _))

  have hE1 : ‖E‖ ≤ 1 :=
    hE.trans ((div_le_one
      (norm_pos_iff.mpr hv0)).2 hlarge)

  have hC : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by positivity [Real.pi_pos])).ne'

  have hden :
      (Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp
          ((v + ((5/4 : ℝ) : ℂ) - 1/2) *
            Complex.log v - v) ≠ 0 :=
    mul_ne_zero hC (Complex.exp_ne_zero _)

  have heq : gammaRatio v = Complex.exp E := by
    unfold gammaRatio E
    rw [hGamma, Complex.exp_add, ← mul_assoc,
      mul_div_cancel_left₀ _ hden]

  rw [heq]
  exact (Complex.norm_exp_sub_one_le hE1).trans
    ((mul_le_mul_of_nonneg_left
      hE (by norm_num)).trans_eq (by ring))

/-- A fixed numerical threshold in the physical
Mellin variable z = d*w. -/
theorem scaled_factors_close {z : ℂ}
    (hz : 128 ≤ z.re) :
    ‖riemannZeta ((1 + z)/2) - 1‖ ≤ 1/2 ∧
    ‖gammaRatio (z/4) - 1‖ ≤ 1/2 := by
  let s : ℂ := (1 + z)/2
  let v : ℂ := z/4
  have hs : 3 ≤ s.re := by
    dsimp [s]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.one_re]
    linarith

  have hvre : v.re = z.re/4 := by
    dsimp [v]
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]

  have hv : 32 ≤ ‖v‖ := calc
    32 ≤ v.re := by rw [hvre]; linarith
    _ ≤ |v.re| := le_abs_self _
    _ ≤ ‖v‖ := Complex.abs_re_le_norm v

  change ‖riemannZeta s - 1‖ ≤ 1/2 ∧
    ‖gammaRatio v - 1‖ ≤ 1/2
  constructor
  · refine (zeta_tail_bound (by linarith)).trans ?_
    calc
      _ ≤ (2 : ℝ)^(-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (by linarith)
      _ = 1/2 := by norm_num [Real.rpow_neg_one]
  · refine (gammaRatio_error
      (by rw [hvre]; linarith)
      (by linarith)).trans ?_
    exact (div_le_iff₀ (by linarith : 0 < ‖v‖)).2
      (by linarith)

/-- Uniform lower and upper modulus bounds,
obtained without choosing a logarithm. -/
theorem close_one_bounds {u : ℂ}
    (hu : ‖u - 1‖ ≤ 1/2) :
    1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 3/2 := by
  have hl := norm_sub_le u (u - 1)
  have hh := norm_add_le (u - 1) (1 : ℂ)
  rw [sub_sub_cancel, norm_one] at hl
  rw [sub_add_cancel, norm_one] at hh
  constructor <;> linarith

/-- Adapter for physical verticals, lenses
and endpoint disks. Geometry is explicit. -/
theorem factors_on_physical_tube
    {d a C ρ : ℝ} {w : ℂ}
    (hd : 0 ≤ d)
    (hw : a - C*ρ ≤ w.re)
    (hlarge : 128 ≤ d*(a - C*ρ)) :
    ‖riemannZeta ((1 + (d : ℂ)*w)/2) - 1‖ ≤ 1/2 ∧
    ‖gammaRatio ((d : ℂ)*w/4) - 1‖ ≤ 1/2 := by
  apply scaled_factors_close
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact hlarge.trans
    (mul_le_mul_of_nonneg_left hw hd)


end

end Nuttall.DeficitI.OuterWeight
