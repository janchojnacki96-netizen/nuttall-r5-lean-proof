import Nuttall.DeficitIISecondModeTail
import Nuttall.DeficitIISaddleWindowScale
import Nuttall.DeficitIISaddleGaussianError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.OuterWeight

noncomputable section

def c13RelativeTail (d : ℝ) (w : ℂ) : ℂ :=
  dirichletTail d w /
    dirichletTerm 1 ((d : ℂ) * w) - 1

/-- Exact factorization of the entire literal tail. -/
theorem c13_second_factor
    (q : ℕ) (ε : ℝ) (w : ℂ) :
    dirichletTail (4 * (q : ℝ) * ε) w =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (-((q : ℂ) *
            ((2 * Real.log 2 * ε : ℝ) : ℂ) * w)) *
        (1 + c13RelativeTail
          (4 * (q : ℝ) * ε) w) := by

  let d : ℝ := 4 * (q : ℝ) * ε

  have hc :
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
        (Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]

  have hsecond :
      dirichletTerm 1 ((d : ℂ) * w) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp
            (-((q : ℂ) *
              ((2 * Real.log 2 * ε : ℝ) : ℂ) * w)) := by
    dsimp [d]
    rw [secondMode_eq_tempo, hc,
      Complex.ofReal_inv]
    congr 1
    congr 1
    push_cast
    ring

  change dirichletTail d w = _
  rw [← hsecond]
  unfold c13RelativeTail
  change dirichletTail d w =
    dirichletTerm 1 ((d : ℂ) * w) *
      (1 + (dirichletTail d w /
        dirichletTerm 1 ((d : ℂ) * w) - 1))
  field_simp [secondMode_ne_zero] <;> ring

theorem c13_relative_tail_bound
    {q : ℕ}
    {ε c xstar : ℝ}
    {w : ℂ}
    (he : 0 ≤ ε)
    (hx : c * ε^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hlarge : 3 ≤ 4 * (q : ℝ) * c * ε^4) :
    ‖c13RelativeTail
        (4 * (q : ℝ) * ε) w‖ ≤
      5 * Real.exp
        (-2 * c * Real.log (3/2) *
          (q : ℝ) * ε^4) := by
  unfold c13RelativeTail
  rw [secondMode_eq_tempo]
  exact correction_relative_tail_bound
    he hx hw hlarge

/-- The exponentially small relative error
already has the required q^(-1/5) rate. -/
theorem c13_relative_tail_linear
    (q : ℕ)
    (ε c xstar s : ℝ)
    (w : ℂ)
    (hq : 0 < q)
    (hc : 0 < c)
    (hs : 0 < s)
    (he : s ≤ ε)
    (hscale : (q : ℝ) * s^5 = 1)
    (hx : c * ε^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hlarge : 3 ≤ 4 * (q : ℝ) * c * ε^4) :
    ‖c13RelativeTail
        (4 * (q : ℝ) * ε) w‖ ≤
      (5 / (2 * c * Real.log (3/2))) * s := by

  let a : ℝ := 2 * c * Real.log (3/2)

  have ha : 0 < a := by
    dsimp [a]
    exact mul_pos
      (mul_pos (by norm_num) hc)
      (Real.log_pos (by norm_num))

  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq

  have hqsmall :
      (q : ℝ) * s^4 = 1 / s := by
    apply (eq_div_iff hs.ne').mpr
    calc
      _ = (q : ℝ) * s^5 := by ring
      _ = 1 := hscale

  have hqε :
      1 / s ≤ (q : ℝ) * ε^4 := by
    rw [← hqsmall]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le he 4) hqR.le

  have hExp :
      a / s ≤
        Real.exp (a * (q : ℝ) * ε^4) := by
    have H :
        a / s ≤ a * (q : ℝ) * ε^4 := by
      calc
        _ = a * (1 / s) := by ring
        _ ≤ a * ((q : ℝ) * ε^4) :=
          mul_le_mul_of_nonneg_left hqε ha.le
        _ = _ := by ring
    exact H.trans (by
      linarith [Real.add_one_le_exp
        (a * (q : ℝ) * ε^4)])

  have hdecay :
      Real.exp (-(a * (q : ℝ) * ε^4)) ≤
        s / a := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀
      (Real.exp_pos _)).mpr
    calc
      (1 : ℝ) = (s / a) * (a / s) := by
        field_simp [ha.ne', hs.ne'] <;> ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hExp
          (div_nonneg hs.le ha.le)

  calc
    _ ≤ 5 * Real.exp
          (-2 * c * Real.log (3/2) *
            (q : ℝ) * ε^4) :=
      c13_relative_tail_bound
        (hs.le.trans he) hx hw hlarge
    _ = 5 * Real.exp
          (-(a * (q : ℝ) * ε^4)) := by
      congr 1
      congr 1
      dsimp [a]
      ring
    _ ≤ 5 * (s / a) :=
      mul_le_mul_of_nonneg_left hdecay
        (by norm_num)
    _ = _ := by
      dsimp [a]
      ring

/-- Quantitative Stirling error for the actual
first-mode prefactor, not the full theta weight. -/
theorem c13_first_prefactor_error
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 0 ≤ w.re)
    (hlarge : 32 ≤ d * ‖w‖) :
    ‖firstModePrefactor d w -
      w ^ (7 / 4 : ℂ)‖ ≤
      ‖w ^ (7 / 4 : ℂ)‖ *
        (129 / (d * ‖w‖)) := by

  let X : ℝ := d * ‖w‖

  have hX : 0 < X := by
    dsimp [X]
    linarith

  have harg :
      ‖(d : ℂ) * w / 4‖ = X / 4 := by
    rw [norm_div, norm_mul,
      Complex.norm_of_nonneg hd.le]
    simp [X]

  have hargre :
      0 ≤ ((d : ℂ) * w / 4).re := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ)
      by norm_num, Complex.div_ofReal_re,
      Complex.re_ofReal_mul]
    positivity

  have hgamma :
      ‖gammaFactor d w - 1‖ ≤ 64 / X := by
    unfold gammaFactor
    have H :=
      gammaRatio_error hargre
        (show 8 ≤ ‖(d : ℂ) * w / 4‖ by
          rw [harg]
          dsimp [X]
          linarith)
    rw [harg] at H
    calc
      _ ≤ 16 / (X / 4) := H
      _ = _ := by
        field_simp [hX.ne'] <;> ring

  have hrat :
      ‖ratFactor d w - 1‖ = 1 / X := by
    unfold ratFactor
    rw [show
      1 - ((d : ℂ) * w)⁻¹ - 1 =
        -((d : ℂ) * w)⁻¹ by ring,
      norm_neg, norm_inv, norm_mul,
      Complex.norm_of_nonneg hd.le,
      one_div]
    rfl

  have hrat2 :
      ‖ratFactor d w‖ ≤ 2 := by
    have hinv : 1 / X ≤ 1 :=
      (div_le_iff₀ hX).mpr
        (by dsimp [X]; linarith)
    calc
      ‖ratFactor d w‖ =
          ‖(ratFactor d w - 1) + 1‖ := by
        congr 1
        ring
      _ ≤ ‖ratFactor d w - 1‖ +
            ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [hrat, norm_one]
        linarith

  have hprod :
      ‖ratFactor d w * gammaFactor d w - 1‖ ≤
        129 / X := by
    rw [show
      ratFactor d w * gammaFactor d w - 1 =
        ratFactor d w * (gammaFactor d w - 1) +
          (ratFactor d w - 1)
      by ring]
    calc
      _ ≤ ‖ratFactor d w *
            (gammaFactor d w - 1)‖ +
            ‖ratFactor d w - 1‖ :=
        norm_add_le _ _
      _ ≤ 2 * (64 / X) + 1 / X := by
        rw [norm_mul, hrat]
        exact add_le_add
          (mul_le_mul hrat2 hgamma
            (norm_nonneg _) (by norm_num))
          le_rfl
      _ = _ := by ring

  unfold firstModePrefactor
  rw [show
    w ^ (7 / 4 : ℂ) * ratFactor d w *
      gammaFactor d w - w ^ (7 / 4 : ℂ) =
    w ^ (7 / 4 : ℂ) *
      (ratFactor d w * gammaFactor d w - 1)
    by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left
    hprod (norm_nonneg _)

/-- The actual f0 = w^(7/4) is Lipschitz on
a bounded convex subset of the right half-plane. -/
theorem c13_f0_lipschitz
    (S : Set ℂ)
    (R : ℝ)
    (hS : Convex ℝ S)
    (hre : ∀ w ∈ S, 0 < w.re)
    (hR : ∀ w ∈ S, ‖w‖ ≤ R)
    (z w : ℂ)
    (hz : z ∈ S)
    (hw : w ∈ S) :
    ‖w ^ (7 / 4 : ℂ) -
      z ^ (7 / 4 : ℂ)‖ ≤
      ((7 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) *
        ‖w - z‖ := by

  have hd (v : ℂ) (hv : v ∈ S) :
      HasDerivWithinAt
        (fun u : ℂ => u ^ (7 / 4 : ℂ))
        ((7 / 4 : ℂ) * v ^ (3 / 4 : ℂ))
        S v := by
    have hslit : v ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (hre v hv))
    have H :=
      (hasDerivAt_id v).cpow_const
        (c := (7 / 4 : ℂ)) hslit
    have he :
        (7 / 4 : ℂ) - 1 = 3 / 4 := by norm_num
    simpa only [he, mul_one] using
      H.hasDerivWithinAt

  have hb (v : ℂ) (hv : v ∈ S) :
      ‖(7 / 4 : ℂ) * v ^ (3 / 4 : ℂ)‖ ≤
        (7 / 4 : ℝ) * R ^ (3 / 4 : ℝ) := by
    rw [norm_mul,
      show (7 / 4 : ℂ) =
        ((7 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num),
      show (3 / 4 : ℂ) =
        ((3 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow
        (norm_nonneg _) (hR v hv) (by norm_num))
      (by norm_num)

  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb hS hz hw

/-- Literal effective amplitude: the Stirling
correction, movement of f0, and all higher theta
modes are included in one explicit estimate. -/
theorem c13_literal_amplitude_error
    (d : ℝ) (z w : ℂ)
    (P L W τ : ℝ)
    (hd : 0 < d)
    (hw : 0 ≤ w.re)
    (hlarge : 32 ≤ d * ‖w‖)
    (hP : ‖w ^ (7 / 4 : ℂ)‖ ≤ P)
    (hmove :
      ‖w ^ (7 / 4 : ℂ) -
        z ^ (7 / 4 : ℂ)‖ ≤ L * W)
    (htail : ‖c13RelativeTail d w‖ ≤ τ) :
    let η := P * (129 / (d * ‖w‖)) + L * W
    ‖firstModePrefactor d w *
        (1 + c13RelativeTail d w) -
      z ^ (7 / 4 : ℂ)‖ ≤
        η + (‖z ^ (7 / 4 : ℂ)‖ + η) * τ := by

  let η := P * (129 / (d * ‖w‖)) + L * W

  have hden : 0 < d * ‖w‖ := by linarith

  have hf :
      ‖firstModePrefactor d w -
        z ^ (7 / 4 : ℂ)‖ ≤ η := by

    rw [show
      firstModePrefactor d w -
        z ^ (7 / 4 : ℂ) =
      (firstModePrefactor d w -
        w ^ (7 / 4 : ℂ)) +
      (w ^ (7 / 4 : ℂ) -
        z ^ (7 / 4 : ℂ))
      by ring]

    calc
      _ ≤
          ‖firstModePrefactor d w -
            w ^ (7 / 4 : ℂ)‖ +
          ‖w ^ (7 / 4 : ℂ) -
            z ^ (7 / 4 : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ _ :=
        add_le_add
          ((c13_first_prefactor_error
            hd hw hlarge).trans
            (mul_le_mul_of_nonneg_right
              hP (by positivity)))
          hmove

  exact c12_effective_amplitude
    (firstModePrefactor d w)
    (z ^ (7 / 4 : ℂ))
    (c13RelativeTail d w)
    η τ
    ((norm_nonneg _).trans hf)
    hf htail

end
end Nuttall.DeficitII
