import Nuttall.DeficitIICorrectionLipschitzFTC
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter Set
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

def c13Scale (q : ℝ) : ℝ :=
  q ^ (-(1 / 5 : ℝ))

def c13Width (q : ℝ) : ℝ :=
  (c13Scale q) ^ 2

theorem c13_scale_pos
    {q : ℝ} (hq : 0 < q) :
    0 < c13Scale q :=
  Real.rpow_pos_of_pos hq _

theorem c13_width_pos
    {q : ℝ} (hq : 0 < q) :
    0 < c13Width q :=
  pow_pos (c13_scale_pos hq) 2

theorem c13_scale_identity
    {q : ℝ} (hq : 0 < q) :
    q * (c13Scale q) ^ 5 = 1 := by
  unfold c13Scale
  rw [← Real.rpow_mul_natCast hq.le,
    show -(1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg_one,
    mul_inv_cancel₀ hq.ne']

theorem c13_width_eq
    {q : ℝ} (hq : 0 < q) :
    c13Width q = q ^ (-(2 / 5 : ℝ)) := by
  unfold c13Width c13Scale
  rw [← Real.rpow_mul_natCast hq.le]
  congr 1
  norm_num

/-- Arbitrarily small relative width, without D13. -/
theorem c13_scale_eventually_le
    {ι : Type*}
    (l : Filter ι)
    (q ε : ι → ℝ)
    (a c : ℝ)
    (ha : 0 < a)
    (hc : 0 < c)
    (hq : Tendsto q l atTop)
    (he : ∀ᶠ i in l,
      c ≤ ε i * Real.log (q i)) :
    ∀ᶠ i in l,
      c13Scale (q i) ≤ a * ε i := by
  have H :=
    (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 5)
    ).comp_tendsto hq

  filter_upwards
    [H.bound (mul_pos ha hc), he,
      hq.eventually_ge_atTop (2 : ℝ)]
    with i hi hei hqi

  have hq0 : 0 < q i := by linarith

  have hl : 0 < Real.log (q i) :=
    Real.log_pos (by linarith)

  have hp :
      0 < (q i) ^ (1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos hq0 _

  have hlog :
      Real.log (q i) ≤
        (a * c) * (q i) ^ (1 / 5 : ℝ) := by
    simpa only [Function.comp_def, Real.norm_eq_abs,
      abs_of_pos hl, abs_of_pos hp] using hi

  apply le_of_mul_le_mul_right ?_ hl

  calc
    c13Scale (q i) * Real.log (q i) =
        Real.log (q i) /
          (q i) ^ (1 / 5 : ℝ) := by
      unfold c13Scale
      rw [Real.rpow_neg hq0.le, div_eq_mul_inv]
      ring
    _ ≤ a * c :=
      (div_le_iff₀ hp).mpr hlog
    _ ≤ a * (ε i * Real.log (q i)) :=
      mul_le_mul_of_nonneg_left hei ha.le
    _ = _ := by ring

/-- Actual upper window lies on the vertical tail. -/
theorem c13_upper_window_on_contour
    (q b xstar ε ystar : ℝ)
    (χ : ℝ → ℝ)
    (hq : 0 < q)
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hgap : b + c13Width q < ystar)
    (u : ℝ)
    (hu : |u| ≤ c13Width q) :
    correctionPoint b xstar ε χ (ystar + u) =
      cartPoint xstar ystar +
        Complex.I * (u : ℂ) := by

  have hu₀ := (abs_le.mp hu).1

  have hy : b < ystar + u := by
    linarith

  have hy₀ : 0 ≤ ystar + u :=
    hb.trans hy.le

  have H :
      b < |ystar + u| := by
    rw [abs_of_nonneg hy₀]
    exact hy

  rw [correctionPoint_eq_vertical_outside
    hb hlo hhi H]

  unfold cartPoint
  push_cast
  ring

end
end Nuttall.DeficitII
