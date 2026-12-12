import Nuttall.DeficitIISaddleActionLift
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology

noncomputable section

def tempoSaddleWindowRadius (B e : ℝ) : ℝ :=
  (B * e) ^ 2 / 32

/-- The same normalized square-root branch
as the one selected at the saddle. -/
def tempoSaddleWindowRoot (z t : ℂ) : ℂ :=
  rootFactor (z ^ 2) z (t - z ^ 2)

theorem tempoSaddleWindowRoot_center (z : ℂ) :
    tempoSaddleWindowRoot z (z ^ 2) = z := by
  simp [tempoSaddleWindowRoot, rootFactor_zero]

theorem tempoSaddleWindowRoot_ne
    {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    tempoSaddleWindowRoot z t ≠ 0 := by
  unfold tempoSaddleWindowRoot rootFactor
  exact mul_ne_zero hz (Complex.exp_ne_zero _)

/-- Analytic square root on a disk avoiding
the branch point, with exact square identity. -/
theorem tempoSaddleWindowRoot_data
    {z t : ℂ} (hz : z ≠ 0)
    (ht : t ∈ ball (z ^ 2) (‖z‖ ^ 2 / 2)) :
    AnalyticAt ℂ (tempoSaddleWindowRoot z) t ∧
      tempoSaddleWindowRoot z t ^ 2 = t := by

  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz

  have hnear :
      ‖t - z ^ 2‖ < ‖z‖ ^ 2 / 2 := by
    simpa [mem_ball, dist_eq_norm] using ht

  have hfrac :
      ‖(t - z ^ 2) / z ^ 2‖ < 1 / 2 := by
    rw [Complex.norm_div, Complex.norm_pow]
    apply (div_lt_iff₀ (pow_pos hn 2)).mpr
    linarith only [hnear]

  have hre :
      0 < (1 + (t - z ^ 2) / z ^ 2).re := by
    have hh :=
      (Complex.abs_re_le_norm
        ((t - z ^ 2) / z ^ 2)).trans_lt hfrac
    have hlo := (abs_lt.mp hh).1
    rw [Complex.add_re, Complex.one_re]
    linarith only [hlo]

  have hslit :
      1 + (t - z ^ 2) / z ^ 2 ∈
        Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)

  have harg :
      AnalyticAt ℂ
        (fun v : ℂ => 1 + (v - z ^ 2) / z ^ 2) t :=
    analyticAt_const.add
      ((analyticAt_id.sub analyticAt_const).div_const)

  have hlog :
      AnalyticAt ℂ
        (fun v : ℂ =>
          Complex.log (1 + (v - z ^ 2) / z ^ 2) / 2) t :=
    (harg.clog hslit).div_const

  constructor

  · unfold tempoSaddleWindowRoot rootFactor
    exact analyticAt_const.mul
      (analyticAt_cexp.comp hlog)

  · calc
      _ = z ^ 2 + (t - z ^ 2) :=
        rootFactor_square
          (pow_ne_zero _ hz) rfl
          (Complex.slitPlane_ne_zero hslit)
      _ = t := by ring

theorem tempoSaddleWindowRoot_hasDerivAt
    {z t : ℂ} (hz : z ≠ 0)
    (ht : t ∈ ball (z ^ 2) (‖z‖ ^ 2 / 2)) :
    HasDerivAt (tempoSaddleWindowRoot z)
      (1 / (2 * tempoSaddleWindowRoot z t)) t := by

  let Z := tempoSaddleWindowRoot z

  have ha := (tempoSaddleWindowRoot_data hz ht).1

  have hd : HasDerivAt Z (deriv Z t) t :=
    ha.differentiableAt.hasDerivAt

  have hsq :
      HasDerivAt (fun v : ℂ => Z v ^ 2)
        (2 * Z t * deriv Z t) t := by
    have hh := hd.pow 2
    change HasDerivAt (fun v : ℂ => Z v ^ 2)
      ((2 : ℂ) * Z t ^ (2 - 1 : ℕ) * deriv Z t) t at hh
    norm_num at hh
    exact hh

  have heq :
      (fun v : ℂ => v) =ᶠ[𝓝 t]
        (fun v => Z v ^ 2) := by

    filter_upwards [
      Metric.isOpen_ball.mem_nhds ht] with v hv

    exact (tempoSaddleWindowRoot_data hz hv).2.symm

  have hh :=
    (hsq.congr_of_eventuallyEq heq).unique
      (hasDerivAt_id' t)

  have hn : 2 * Z t ≠ 0 :=
    mul_ne_zero (by norm_num)
      (tempoSaddleWindowRoot_ne hz t)

  have hdval :
      deriv Z t = 1 / (2 * Z t) :=
    (eq_div_iff hn).mpr (by
      calc
        _ = 2 * Z t * deriv Z t := by ring
        _ = 1 := hh)

  rw [← hdval]
  exact hd

/-- Physical w-derivative, expressed in t. -/
def tempoSaddleWindowRate
    (H : ℂ → ℂ) (z c t : ℂ) : ℂ :=
  tempoSaddleWindowRoot z t * H t - c

/-- Literal action on the selected local sheet.

Phi is instantiated with tempoSaddleLiftedPhase
from D12a. -/
def tempoSaddleWindowAction
    (Phi : ℂ → ℂ) (A z c t : ℂ) : ℂ :=
  Phi (tempoSaddleWindowRoot z t) -
    c * (A + Complex.I * t)

/-- Exact physical derivative of the action
in the regular t coordinate. -/
theorem tempoSaddleWindowAction_hasDerivAt
    (Phi H : ℂ → ℂ) (A z c t : ℂ)
    (hz : z ≠ 0)
    (ht : t ∈ ball (z ^ 2) (‖z‖ ^ 2 / 2))
    (hPhi : HasDerivAt Phi
      (2 * Complex.I *
        tempoSaddleWindowRoot z t ^ 2 *
        H (tempoSaddleWindowRoot z t ^ 2))
      (tempoSaddleWindowRoot z t)) :
    HasDerivAt (tempoSaddleWindowAction Phi A z c)
      (Complex.I * tempoSaddleWindowRate H z c t)
      t := by

  let Z := tempoSaddleWindowRoot z

  have hZ := tempoSaddleWindowRoot_hasDerivAt hz ht
  have hsq := (tempoSaddleWindowRoot_data hz ht).2
  have hne := tempoSaddleWindowRoot_ne hz t

  have hlin :
      HasDerivAt
        (fun v : ℂ => c * (A + Complex.I * v))
        (c * Complex.I) t := by
    simpa using
      ((((hasDerivAt_id' t).const_mul Complex.I).const_add A).const_mul c)

  have hh := (hPhi.comp t hZ).sub hlin

  change HasDerivAt
    (tempoSaddleWindowAction Phi A z c)
    ((2 * Complex.I * Z t ^ 2 * H (Z t ^ 2)) *
      (1 / (2 * Z t)) - c * Complex.I) t at hh

  have heq :
      (2 * Complex.I * Z t ^ 2 * H (Z t ^ 2)) *
        (1 / (2 * Z t)) - c * Complex.I =
      Complex.I * tempoSaddleWindowRate H z c t := by
    rw [show H (Z t ^ 2) = H t from congrArg H hsq]
    unfold tempoSaddleWindowRate
    change
      2 * Complex.I * Z t ^ 2 * H t *
        (1 / (2 * Z t)) - c * Complex.I =
      Complex.I * (Z t * H t - c)
    field_simp [hne] <;> ring

  rwa [heq] at hh

/-- Exact curvature at the stationary point.

Division by I converts the t derivative
into the physical w derivative. -/
theorem tempoSaddleWindow_curvature
    (H : ℂ → ℂ) {z c : ℂ}
    (hz : z ≠ 0)
    (hH : AnalyticAt ℂ H (z ^ 2)) :
    deriv (tempoSaddleWindowRate H z c) (z ^ 2) /
      Complex.I =
      (H (z ^ 2) + 2 * z ^ 2 * deriv H (z ^ 2)) /
        (2 * Complex.I * z) := by

  have ht :
      z ^ 2 ∈ ball (z ^ 2) (‖z‖ ^ 2 / 2) :=
    mem_ball_self
      (div_pos (pow_pos (norm_pos_iff.mpr hz) 2)
        (by norm_num))

  have hZ :=
    tempoSaddleWindowRoot_hasDerivAt hz ht

  have hd :=
    (hZ.mul hH.differentiableAt.hasDerivAt).sub_const c

  have hRate :
      HasDerivAt (tempoSaddleWindowRate H z c)
        ((1 / (2 * z)) * H (z ^ 2) +
          z * deriv H (z ^ 2)) (z ^ 2) := by

    change HasDerivAt (fun v : ℂ => tempoSaddleWindowRoot z v * H v - c) _ _ at hd
    exact hd.congr_deriv (by rw [tempoSaddleWindowRoot_center])

  rw [hRate.deriv]
  field_simp [hz, Complex.I_ne_zero] <;> ring

/-- A common O(e) bound for the actual rate
throughout the enlarged saddle disk. -/
theorem tempoSaddleWindow_rate_bound
    (H : ℂ → ℂ) {z : ℂ}
    {B e K M rH : ℝ}
    (hB : 0 < B)
    (he : 0 < e)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ K * e)
    (hstation :
      z * H (z ^ 2) = ((B * e : ℝ) : ℂ))
    (hHcenter : ‖H (z ^ 2)‖ ≤ 2)
    (hH : ∀ t ∈ ball (0 : ℂ) rH,
      AnalyticAt ℂ H t ∧ ‖H t‖ ≤ M)
    (hsmall : ((K + B) * e) ^ 2 < rH) :
    ∀ t ∈ ball (z ^ 2)
        (3 * tempoSaddleWindowRadius B e),
      AnalyticAt ℂ
        (tempoSaddleWindowRate H z ((B * e : ℝ) : ℂ)) t ∧
      ‖tempoSaddleWindowRate H z ((B * e : ℝ) : ℂ) t‖
        ≤ (M * (K + B) + B) * e := by

  have hBe : 0 < B * e := mul_pos hB he

  have hnorm :
      ‖z‖ * ‖H (z ^ 2)‖ = B * e := by
    simpa only [Complex.norm_mul,
      Complex.norm_of_nonneg hBe.le]
      using congrArg norm hstation

  have hzlo : B * e / 2 ≤ ‖z‖ := by
    have hh :=
      mul_le_mul_of_nonneg_left
        hHcenter (norm_nonneg z)
    linarith only [hnorm, hh]

  have hz0 : z ≠ 0 :=
    norm_pos_iff.mp
      ((div_pos hBe (by norm_num)).trans_le hzlo)

  have hlo2 :=
    pow_le_pow_left₀
      (by positivity : 0 ≤ B * e / 2)
      hzlo 2

  have hup2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz 2

  have hrad :
      3 * tempoSaddleWindowRadius B e <
        ‖z‖ ^ 2 / 2 := by
    unfold tempoSaddleWindowRadius
    nlinarith only [hlo2, pow_pos hBe 2]

  intro t ht

  have ht' :=
    ball_subset_ball hrad.le ht

  obtain ⟨hZa, hZsq⟩ :=
    tempoSaddleWindowRoot_data hz0 ht'

  have hdist :
      ‖t - z ^ 2‖ <
        3 * tempoSaddleWindowRadius B e := by
    simpa [mem_ball, dist_eq_norm] using ht

  have htri := norm_add_le (t - z ^ 2) (z ^ 2)
  rw [sub_add_cancel, Complex.norm_pow] at htri

  have hcross :
      0 ≤ (K * e) * (B * e) := by positivity

  have htn :
      ‖t‖ ≤ ((K + B) * e) ^ 2 := by
    unfold tempoSaddleWindowRadius at hdist
    nlinarith only
      [htri, hdist, hup2, hcross, sq_nonneg (B * e)]

  have htH : t ∈ ball (0 : ℂ) rH := by
    rw [mem_ball, dist_zero_right]
    exact htn.trans_lt hsmall

  have hZn :
      ‖tempoSaddleWindowRoot z t‖ ≤ (K + B) * e := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (by positivity)).mp
    rw [← Complex.norm_pow, hZsq]
    exact htn

  constructor

  · exact (hZa.mul (hH t htH).1).sub analyticAt_const

  · unfold tempoSaddleWindowRate
    calc
      _ ≤ ‖tempoSaddleWindowRoot z t * H t‖ +
          ‖((B * e : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
      _ ≤ ((K + B) * e) * M + B * e := by
        rw [Complex.norm_mul,
          Complex.norm_of_nonneg hBe.le]
        exact add_le_add_left
          (mul_le_mul hZn (hH t htH).2
            (norm_nonneg _) (by positivity)) _
      _ = _ := by ring

/-- Cauchy's estimate with a spare surrounding
disk. Uniform at every point of the inner disk. -/
theorem tempoSaddleWindow_cauchy_third
    (G : ℂ → ℂ) {center t : ℂ}
    {r L : ℝ} (hr : 0 < r)
    (hG : ∀ u ∈ ball center (3 * r),
      AnalyticAt ℂ G u ∧ ‖G u‖ ≤ L)
    (ht : t ∈ closedBall center r) :
    ‖deriv (deriv G) t‖ ≤ 2 * L / r ^ 2 := by

  have hsub :
      closedBall t r ⊆ ball center (3 * r) := by
    intro u hu
    have hh := dist_triangle u t center
    rw [mem_closedBall] at hu ht
    rw [mem_ball]
    linarith only [hh, hu, ht, hr]

  have hDiff :
      DifferentiableOn ℂ G (ball center (3 * r)) :=
    fun u hu =>
      (hG u hu).1.differentiableAt.differentiableWithinAt

  have hh :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := G) (c := t) (R := r) (C := L)
      2 hr (hDiff.diffContOnCl_ball hsub)
      (fun u hu => by
        apply (hG u (hsub _)).2
        rw [mem_sphere] at hu
        exact mem_closedBall.mpr hu.le)

  have hiter :
      iteratedDeriv 2 G = deriv (deriv G) := by
    rw [show (2 : ℕ) = 1 + 1 by decide,
      iteratedDeriv_succ, iteratedDeriv_one]

  norm_num [hiter] at hh
  exact hh

end

end Nuttall.DeficitII
