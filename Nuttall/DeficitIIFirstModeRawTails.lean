import Nuttall.DeficitIIFirstModeSector
import Nuttall.DeficitICauchyRayPhysicalMellin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterLog

noncomputable section

set_option autoImplicit false

def firstModeWeighted
    (q j : ℕ) (d ε : ℝ)
    (P : Polynomial ℂ) (w : ℂ) : ℂ :=
  w^j*P.eval w*firstModeWeight q d ε w

theorem firstModeWeighted_analyticOnNhd
    {d : ℝ} (hd : 0 < d)
    (q j : ℕ) (ε : ℝ) (P : Polynomial ℂ) :
    AnalyticOnNhd ℂ
      (firstModeWeighted q j d ε P)
      Complex.slitPlane := by
  refine DifferentiableOn.analyticOnNhd ?_
    Complex.isOpen_slitPlane
  intro w hw
  have hp : DifferentiableAt ℂ
      (fun z : ℂ => z^j) w := by fun_prop
  have hP : DifferentiableAt ℂ P.eval w :=
    P.differentiableAt
  have hF :=
    (firstModeWeight_analyticOnNhd_slitPlane
      hd q ε w hw).differentiableAt
  exact ((hp.mul hP).mul hF).differentiableWithinAt

/-- Both signs of the imaginary coordinate.
    A deliberately non-optimal angular constant. -/
theorem signed_im_mul_arg_lower
    {w : ℂ} (hy : 0 < |w.im|)
    (hxy : |w.re| ≤ |w.im|) :
    |w.im| / 2 ≤ w.im*w.arg := by

  have hn : ‖w‖ ≤ 2*|w.im| :=
    (Complex.norm_le_abs_re_add_abs_im w).trans
      (by linarith only [hxy])

  have hn0 : 0 < ‖w‖ :=
    hy.trans_le (Complex.abs_im_le_norm w)

  have H :
      |Real.sin w.arg| ≤ |w.arg| :=
    Real.abs_sin_le_abs

  rw [Complex.sin_arg, abs_div,
    abs_of_nonneg (norm_nonneg w)] at H

  have hhalf : (1/2:ℝ) ≤ |w.im| / ‖w‖ :=
    (le_div_iff₀ hn0).2 (by linarith only [hn])

  have harg : (1/2:ℝ) ≤ |w.arg| :=
    hhalf.trans H

  have hsign :
      w.im*w.arg = |w.im| * |w.arg| := by
    by_cases hi : 0 ≤ w.im
    · rw [abs_of_nonneg hi,
        abs_of_nonneg
          (Complex.arg_nonneg_iff.mpr hi)]
    · have hi' := lt_of_not_ge hi
      rw [abs_of_neg hi',
        abs_of_neg
          (Complex.arg_neg_iff.mpr hi')]
      ring

  rw [hsign]
  calc
    _ = |w.im| * (1/2:ℝ) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        harg (abs_nonneg _)

/-- Exact real exponent of the raw first mode.
    This is not the normalized exterior phase. -/
theorem firstMode_raw_exponent_re
    (q : ℕ) (ε : ℝ) (w : ℂ) :
    (-((q:ℂ)*physicalMellinPotential ε w)).re =
      (q:ℝ)*(
        (ε*w.re-2)*Real.log ‖w‖ +
        w.re -
        ε*(9/4-2*Real.log 2)*w.re -
        ε*w.im*w.arg) := by
  unfold physicalMellinPotential
  simp [Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im,
    Complex.log_re, Complex.log_im] <;> ring

/-- Quantitative conversion of arbitrary fixed
    polynomial growth times exponential decay
    into an inverse-square bound. -/
theorem polynomial_exp_invSq
    {k y : ℝ} (hk : 0 < k) (hy : 0 < y)
    (N : ℕ) :
    y^N*Real.exp (-(k*y)) ≤
      (((N+2).factorial:ℝ)/k^(N+2))/y^2 := by

  have hfac : 0 < ((N+2).factorial:ℝ) :=
    by exact_mod_cast Nat.factorial_pos (N+2)

  have hTaylor :=
    Real.pow_div_factorial_le_exp
      (k*y) (by positivity) (N+2)

  have h :=
    (div_le_iff₀ hfac).mp hTaylor

  rw [mul_pow, pow_add y N 2] at h

  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]

  apply (div_le_div_iff₀
    (Real.exp_pos _)
    (mul_pos (pow_pos hk _) (pow_pos hy _))).2

  calc
    _ = k^(N+2)*(y^N*y^2) := by ring
    _ ≤ _ := h.trans_eq (by ring)

/-- One constant for both high half-strips.
    Neither a positive real part nor the full
    Dirichlet series is used. -/
theorem firstModeWeighted_highStrip
    {q : ℕ} (hq : 0 < q)
    {d ε M : ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hM : 0 ≤ M)
    (heM : ε*M ≤ 2)
    (j : ℕ) (P : Polynomial ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ w : ℂ,
        |w.re| ≤ M →
        1 ≤ |w.im| →
        2*M ≤ |w.im| →
        ‖firstModeWeighted q j d ε P w‖
          ≤ A/|w.im|^2 := by

  let Q : Polynomial ℂ :=
    Polynomial.X^j*P

  have hQeval (w : ℂ) :
      Q.eval w = w^j*P.eval w := by
    simp [Q]

  obtain ⟨BP,hBP,hP⟩ :=
    cauchyRay_polynomial_strip_growth Q 0 hM

  let N := Q.natDegree+2
  let k := (q:ℝ)*ε/2
  let C : ℝ := 9/4-2*Real.log 2
  let E := (q:ℝ)*(M+ε*M*|C|)
  let B := 9*BP*Real.exp E
  let A := B*(((N+2).factorial:ℝ)/k^(N+2))

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hk : 0 < k := by unfold k; positivity
  have hd0 : 0 < d := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hA : 0 ≤ A := by unfold A; positivity

  refine ⟨A,hA,?_⟩
  intro w hx hy hwide

  let Y := |w.im|

  have hy0 : 0 < Y := by
    change 0 < |w.im|
    linarith only [hy]

  have hn1 : 1 ≤ ‖w‖ :=
    hy.trans (Complex.abs_im_le_norm w)

  have hxy : |w.re| ≤ |w.im| := by
    linarith only [hx,hwide,hM]

  have hn : ‖w‖ ≤ 2*Y := by
    exact
      (Complex.norm_le_abs_re_add_abs_im w).trans
        (by dsimp [Y]; linarith only [hxy])

  have hsector : -‖w‖/2 ≤ w.re := by
    linarith only
      [(abs_le.mp hx).1, hwide,
       Complex.abs_im_le_norm w]

  have hlarge : 144 ≤ d*‖w‖ :=
    hd.trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hn1 hd0.le)

  obtain ⟨_,hRat,hGamma⟩ :=
    firstMode_sector_factor_data
      hd0 hsector hlarge

  have hclose (z : ℂ)
      (hz : ‖z-1‖ ≤ 1/2) :
      ‖z‖ ≤ 3/2 := by
    have H := norm_add_le (z-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at H
    linarith only [H,hz]

  have hpow :
      ‖w‖^(7/4:ℝ) ≤ 4*Y^2 := by
    calc
      _ ≤ ‖w‖^(2:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          hn1 (by norm_num)
      _ = ‖w‖^2 := Real.rpow_two _
      _ ≤ (2*Y)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := by ring

  have hPref :
      ‖firstModePrefactor d w‖ ≤ 9*Y^2 := by
    unfold firstModePrefactor
    simp only [norm_mul]
    rw [show (7/4:ℂ) =
      ((7/4:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_real]
    calc
      _ ≤ (4*Y^2)*(3/2)*(3/2) :=
        mul_le_mul
          (mul_le_mul hpow (hclose _ hRat)
            (norm_nonneg _) (by positivity))
          (hclose _ hGamma)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have hlog : 0 ≤ Real.log ‖w‖ :=
    Real.log_nonneg hn1

  have hxhi := (abs_le.mp hx).2

  have hcoef : ε*w.re ≤ 2 :=
    (mul_le_mul_of_nonneg_left hxhi he.le).trans heM

  have hLogTerm :
      (ε*w.re-2)*Real.log ‖w‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hcoef) hlog

  have hCross : -(C*w.re) ≤ M*|C| := by
    calc
      _ ≤ |C*w.re| := neg_le_abs _
      _ = |C| * |w.re| := abs_mul _ _
      _ ≤ |C| * M :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = _ := by ring

  have hCrossε :=
    mul_le_mul_of_nonneg_left hCross he.le

  have hAngle :=
    signed_im_mul_arg_lower hy0 hxy

  have hAngleε :=
    mul_le_mul_of_nonneg_left hAngle he.le

  have hBase :
      (ε*w.re-2)*Real.log ‖w‖ +
        w.re-ε*C*w.re-ε*w.im*w.arg ≤
          M+ε*M*|C|-ε*Y/2 := by
    nlinarith only
      [hLogTerm,hxhi,hCrossε,hAngleε]

  have hExpRe :
      (-((q:ℂ)*physicalMellinPotential ε w)).re
        ≤ E-k*Y := by
    rw [firstMode_raw_exponent_re]
    change
      (q:ℝ)*((ε*w.re-2)*Real.log ‖w‖ +
        w.re-ε*C*w.re-ε*w.im*w.arg)
        ≤ E-k*Y
    have H :=
      mul_le_mul_of_nonneg_left hBase hqR.le
    dsimp [E,k]
    nlinarith only [H]

  have hExp :
      Real.exp
        (-((q:ℂ)*physicalMellinPotential ε w)).re
        ≤ Real.exp E*Real.exp (-(k*Y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hExpRe]

  have hPval :
      ‖Q.eval w‖ ≤ BP*Y^Q.natDegree :=
    hP w (by simpa only [sub_zero] using hx) hy

  have hProd :
      ‖Q.eval w‖*‖firstModePrefactor d w‖
        ≤ (9*BP)*Y^N := by
    calc
      _ ≤ (BP*Y^Q.natDegree)*(9*Y^2) :=
        mul_le_mul hPval hPref
          (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp [N]
        rw [pow_add]
        ring

  have heq :
      firstModeWeighted q j d ε P w =
        (Q.eval w*firstModePrefactor d w)*
          Complex.exp
            (-((q:ℂ)*physicalMellinPotential ε w)) := by
    unfold firstModeWeighted firstModeWeight
    rw [hQeval]
    ring

  rw [heq,norm_mul,norm_mul,Complex.norm_exp]

  calc
    _ ≤ ((9*BP)*Y^N)*
          (Real.exp E*Real.exp (-(k*Y))) :=
        mul_le_mul hProd hExp
          (Real.exp_nonneg _) (by positivity)
    _ = B*(Y^N*Real.exp (-(k*Y))) := by
        unfold B
        ring
    _ ≤ B*((((N+2).factorial:ℝ)/k^(N+2))/Y^2) :=
        mul_le_mul_of_nonneg_left
          (polynomial_exp_invSq hk hy0 N) hB
    _ = A/|w.im|^2 := by
        unfold A Y
        ring

end
end Nuttall.DeficitII
