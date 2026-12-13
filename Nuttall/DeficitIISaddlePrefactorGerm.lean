import Nuttall.DeficitIISaddlePrefactorScale
import Nuttall.DeficitIISaddleActionFactor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

/-- Principal square-root, with an explicit
logarithmic branch. -/
def tempoPrefactorRoot (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / 2)

theorem tempoPrefactorRoot_ne (z : ℂ) :
    tempoPrefactorRoot z ≠ 0 :=
  Complex.exp_ne_zero _

theorem tempoPrefactorRoot_square
    {z : ℂ} (hz : z ≠ 0) :
    tempoPrefactorRoot z ^ 2 = z := by

  unfold tempoPrefactorRoot
  rw [pow_two, ← Complex.exp_add]

  rw [show Complex.log z / 2 + Complex.log z / 2 =
    Complex.log z by ring]

  exact Complex.exp_log hz

theorem tempoPrefactorRoot_re_pos
    {z : ℂ} (hz : z ∈ slitPlane) :
    0 < (tempoPrefactorRoot z).re := by

  have hlo := Complex.neg_pi_lt_arg z

  have hhi : z.arg < Real.pi := by
    apply Complex.arg_lt_pi_iff.mpr
    rcases Complex.mem_slitPlane_iff.mp hz with h | h
    · exact Or.inl h.le
    · exact Or.inr h

  unfold tempoPrefactorRoot
  rw [Complex.exp_re]

  have him :
      (Complex.log z / 2).im = z.arg / 2 := by

    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_im, Complex.log_im]

  rw [him]

  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith, by linarith⟩)

/-- Scaling by positive epsilon preserves
the chosen square-root branch. -/
theorem tempoPrefactorRoot_scale
    {e : ℝ} {z : ℂ}
    (he : 0 < e)
    (hz : z ≠ 0) :
    tempoPrefactorRoot ((e : ℂ) * z) =
      ((e ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        tempoPrefactorRoot z := by

  unfold tempoPrefactorRoot

  rw [Complex.log_ofReal_mul he hz]

  rw [show
    (((Real.log e : ℝ) : ℂ) + Complex.log z) / 2 =
      ((Real.log e : ℝ) : ℂ) / 2 +
        Complex.log z / 2 by ring]

  rw [Complex.exp_add,
    Real.rpow_def_of_pos he, Complex.ofReal_exp]

  congr 1
  congr 1
  push_cast
  ring

/-- Exact normalization of (19), before taking
any limit. -/
theorem tempoPrefactor_normalization
    {e : ℝ} {f D gp Q : ℂ}
    (he : 0 < e)
    (hQ : Q ≠ 0) :
    ((e ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        f * (Complex.I * gp) /
          (D ^ 2 *
            tempoPrefactorRoot
              (4 * (Real.pi : ℂ) * Q)) =
      (f / D ^ 2) *
        (((e ^ 2 : ℝ) : ℂ) * (Complex.I * gp)) /
          tempoPrefactorRoot
            (4 * (Real.pi : ℂ) * ((e : ℂ) * Q)) := by

  have hP : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have hQ' : 4 * (Real.pi : ℂ) * Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hP) hQ

  have hr :=
    tempoPrefactorRoot_scale he hQ'

  have hs :
      tempoPrefactorRoot
        (4 * (Real.pi : ℂ) * ((e : ℂ) * Q)) =
      ((e ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        tempoPrefactorRoot
          (4 * (Real.pi : ℂ) * Q) := by

    rw [show 4 * (Real.pi : ℂ) * ((e : ℂ) * Q) =
      (e : ℂ) * (4 * (Real.pi : ℂ) * Q) by ring]
    exact hr

  have hp :
      e ^ (3 / 2 : ℝ) * e ^ (1 / 2 : ℝ) =
        e ^ (2 : ℕ) := by

    rw [← Real.rpow_add he]
    norm_num

  have hpC :
      ((e ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((e ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
          ((e ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hp

  have heC :
      ((e ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos he _).ne'

  rw [hs]

  by_cases hD : D = 0

  · simp [hD]

  · field_simp [hD, heC, tempoPrefactorRoot_ne]
    rw [← hpC]
    ring

/-- Exact value of the logarithmic Szego ratio
at the limiting upper endpoint. -/
theorem tempoPrefactor_szegoRatio_base :
    Complex.exp
      ((7 / 4 : ℂ) *
        (Complex.log (2 * Complex.I) -
          Complex.log 1 -
          2 * Complex.log (1 + Complex.I))) = 1 := by

  let x : ℂ := 1 + Complex.I

  have hx : 0 < x.re := by simp [x]

  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hx
    exact (lt_irrefl _ hx)

  have ha : |x.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl hx)

  have hargs :
      x.arg + x.arg ∈ Ioc (-Real.pi) Real.pi := by

    obtain ⟨hl, hu⟩ := abs_lt.mp ha
    exact ⟨by linarith, by linarith⟩

  have hlog := Complex.log_mul hx0 hx0 hargs

  have hsq : x * x = 2 * Complex.I := by
    dsimp [x]
    ring_nf
    simp [Complex.I_sq]

  rw [hsq] at hlog

  change Complex.exp
    ((7 / 4 : ℂ) *
      (Complex.log (2 * Complex.I) -
        Complex.log 1 - 2 * Complex.log x)) = 1

  rw [hlog, Complex.log_one]
  rw [show (Complex.log x + Complex.log x - 0 - 2 * Complex.log x) = 0 by ring]
  simp

/-- Nonsingular prefactor assembled from the three
scaled analytic factors. -/
def tempoPrefactorRegular (F G Q : ℂ) : ℂ :=
  F * G /
    tempoPrefactorRoot (4 * (Real.pi : ℂ) * Q)

/-- Analyticity and nonvanishing are separate
consequences of the regular factorization.

This statement requires joint real analyticity,
not merely convergence of the factors. -/
theorem tempoPrefactor_regular_germ
    {p0 : TempoParam}
    {F G Q : TempoParam → ℂ}
    (B : ℝ)
    (hB : 0 < B)
    (hF : AnalyticAt ℝ F p0)
    (hG : AnalyticAt ℝ G p0)
    (hQ : AnalyticAt ℝ Q p0)
    (hF0 : F p0 = 1)
    (hG0 : G p0 = 1 / (4 * (B : ℂ) ^ 2))
    (hQ0 : Q p0 = -Complex.I / (2 * (B : ℂ))) :
    AnalyticAt ℝ
      (fun p => tempoPrefactorRegular
        (F p) (G p) (Q p)) p0 ∧
    tempoPrefactorRegular (F p0) (G p0) (Q p0) =
      1 / (4 * (B : ℂ) ^ 2 *
        tempoPrefactorRoot
          (4 * (Real.pi : ℂ) *
            (-Complex.I / (2 * (B : ℂ))))) ∧
    tempoPrefactorRegular (F p0) (G p0) (Q p0) ≠ 0 := by

  have hBc : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB.ne'

  let W : TempoParam → ℂ :=
    fun p => 4 * (Real.pi : ℂ) * Q p

  have hW : AnalyticAt ℝ W p0 :=
    analyticAt_const.mul hQ

  have hWi : (W p0).im = -(2 * Real.pi / B) := by

    have hQ' : Q p0 = ((-(1 / (2 * B)) : ℝ) : ℂ) * I := by
      rw [hQ0]
      push_cast
      field_simp [hBc]
      <;> ring
    unfold W
    rw [hQ']
    simp [Complex.mul_im, Complex.mul_re]
    <;> field_simp [hB.ne']
    <;> ring

  have hWslit : W p0 ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inr (by
        rw [hWi]
        exact (neg_ne_zero.mpr
          (div_pos
            (mul_pos (by norm_num) Real.pi_pos)
            hB).ne')))

  have hlog :
      AnalyticAt ℝ
        (fun p => Complex.log (W p)) p0 :=
    ((analyticAt_clog hWslit).restrictScalars
      (𝕜 := ℝ)).comp hW

  have hroot :
      AnalyticAt ℝ
        (fun p => tempoPrefactorRoot (W p)) p0 :=
    (analyticAt_cexp.restrictScalars
      (𝕜 := ℝ)).comp (hlog.div_const)

  refine ⟨?_, ?_, ?_⟩

  · exact (hF.mul hG).div hroot
      (tempoPrefactorRoot_ne _)

  · rw [hF0, hG0, hQ0]
    unfold tempoPrefactorRegular
    simp only [one_mul]
    rw [div_div]

  · unfold tempoPrefactorRegular
    rw [hF0, hG0]
    exact div_ne_zero
      (mul_ne_zero one_ne_zero
        (div_ne_zero one_ne_zero
          (mul_ne_zero (by norm_num)
            (pow_ne_zero _ hBc))))
      (tempoPrefactorRoot_ne _)

end

end Nuttall.DeficitII
