module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section
noncomputable section

namespace Nuttall.DeficitI

/-- The unnormalized curved-minus-flat kernel. -/
def cauchyArcError (a r z : ℂ) : ℂ :=
  a / (z + r) - r / (z * (z + r))

theorem cauchyArcError_eq_sub
    {a r z : ℂ}
    (hz : z ≠ 0) (hzr : z + r ≠ 0) :
    (1 + a) / (z + r) - 1 / z =
      cauchyArcError a r z := by
  unfold cauchyArcError
  field_simp [hz, hzr] <;> ring

/-- Exact three-term difference, preserving cancellation
between the curved and flat kernels. -/
theorem cauchyArcError_sub_eq
    {a r z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0)
    (hzr : z + r ≠ 0)
    (hwr : w + r ≠ 0) :
    cauchyArcError a r z -
        cauchyArcError a r w =
      a * (w - z) / ((z + r) * (w + r)) -
      r * (w - z) / (z * w * (w + r)) -
      r * (w - z) / (z * (z + r) * (w + r)) := by
  unfold cauchyArcError
  field_simp [hz, hw, hzr, hwr] <;> ring

private theorem arc_div_le
    {x X y Y : ℝ}
    (hx : x ≤ X) (hX : 0 ≤ X)
    (hY : 0 < Y) (hy : Y ≤ y) :
    x / y ≤ X / Y :=
  (div_le_div_of_nonneg_right hx
    (hY.le.trans hy)).trans
      (div_le_div_of_nonneg_left hX hY hy)

/-- Algebraic short-arc estimates.
All denominator nonvanishing is derived. -/
theorem cauchyArcError_bounds_of_norm_le
    {κ : ℝ} {a r z w : ℂ}
    (hκ : 0 ≤ κ)
    (hw : 0 < ‖w‖)
    (hwz : ‖w‖ ≤ ‖z‖)
    (ha : ‖a‖ ≤ κ * ‖w‖)
    (hr : ‖r‖ ≤ κ * ‖w‖ ^ 2 / 2)
    (hshort : κ * ‖w‖ ≤ 1) :
    z ≠ 0 ∧ w ≠ 0 ∧
      z + r ≠ 0 ∧ w + r ≠ 0 ∧
      ‖cauchyArcError a r z‖ ≤ 3 * κ ∧
      ‖cauchyArcError a r z -
        cauchyArcError a r w‖ ≤
          7 * κ * ‖w - z‖ / ‖z‖ := by

  let U : ℝ := ‖w‖
  let Z : ℝ := ‖z‖
  let H : ℝ := ‖w - z‖

  have hU : 0 < U := hw
  have hUZ : U ≤ Z := hwz
  have hZ : 0 < Z := hU.trans_le hUZ
  have hH : 0 ≤ H := norm_nonneg _

  have ha' : ‖a‖ ≤ κ * U := ha
  have hr' : ‖r‖ ≤ κ * U ^ 2 / 2 := hr
  have hs : κ * U ≤ 1 := hshort

  have hU2 : 0 < U / 2 :=
    div_pos hU (by norm_num)

  have hZ2 : 0 < Z / 2 :=
    div_pos hZ (by norm_num)

  have hrU : ‖r‖ ≤ U / 2 := by
    calc
      _ ≤ κ * U ^ 2 / 2 := hr'
      _ = (κ * U) * U / 2 := by ring
      _ ≤ 1 * U / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs hU.le)
          (by norm_num)
      _ = _ := by ring

  have hV : U / 2 ≤ ‖w + r‖ := by
    have ht := norm_sub_le (w + r) r
    rw [add_sub_cancel_right] at ht
    change U ≤ ‖w + r‖ + ‖r‖ at ht
    linarith only [ht, hrU]

  have hW : Z / 2 ≤ ‖z + r‖ := by
    have ht := norm_sub_le (z + r) r
    rw [add_sub_cancel_right] at ht
    change Z ≤ ‖z + r‖ + ‖r‖ at ht
    linarith only [ht, hrU, hUZ]

  have hW' : U / 2 ≤ ‖z + r‖ :=
    (div_le_div_of_nonneg_right hUZ
      (by norm_num)).trans hW

  have hWp : 0 < ‖z + r‖ :=
    hZ2.trans_le hW

  have hVp : 0 < ‖w + r‖ :=
    hU2.trans_le hV

  have hz0 : z ≠ 0 :=
    norm_pos_iff.mp hZ

  have hw0 : w ≠ 0 :=
    norm_pos_iff.mp hU

  have hzr0 : z + r ≠ 0 :=
    norm_pos_iff.mp hWp

  have hwr0 : w + r ≠ 0 :=
    norm_pos_iff.mp hVp

  have hA : ‖a / (z + r)‖ ≤ 2 * κ := by
    rw [Complex.norm_div]
    calc
      _ ≤ (κ * U) / (U / 2) :=
        arc_div_le ha'
          (mul_nonneg hκ hU.le) hU2 hW'
      _ = _ := by
        field_simp [hU.ne'] <;> ring

  have hR :
      ‖r / (z * (z + r))‖ ≤ κ := by
    simp only [Complex.norm_div, Complex.norm_mul]
    change ‖r‖ / (Z * ‖z + r‖) ≤ κ
    calc
      _ ≤ (κ * U ^ 2 / 2) / (U * (U / 2)) :=
        arc_div_le hr' (by positivity)
          (mul_pos hU hU2)
          (mul_le_mul hUZ hW'
            hU2.le hZ.le)
      _ = _ := by
        field_simp [hU.ne'] <;> ring

  have h1 :
      ‖a * (w - z) /
        ((z + r) * (w + r))‖ ≤
          4 * κ * H / Z := by
    simp only [Complex.norm_div, Complex.norm_mul]
    change
      ‖a‖ * H / (‖z + r‖ * ‖w + r‖) ≤ _
    calc
      _ ≤ (κ * U * H) /
          ((Z / 2) * (U / 2)) :=
        arc_div_le
          (mul_le_mul_of_nonneg_right ha' hH)
          (by positivity)
          (mul_pos hZ2 hU2)
          (mul_le_mul hW hV hU2.le hWp.le)
      _ = _ := by
        field_simp [hU.ne', hZ.ne'] <;> ring

  have h2 :
      ‖r * (w - z) /
        (z * w * (w + r))‖ ≤
          κ * H / Z := by
    simp only [Complex.norm_div, Complex.norm_mul]
    change
      ‖r‖ * H / (Z * U * ‖w + r‖) ≤ _
    calc
      _ ≤ (κ * U ^ 2 / 2 * H) /
          (Z * U * (U / 2)) :=
        arc_div_le
          (mul_le_mul_of_nonneg_right hr' hH)
          (by positivity)
          (mul_pos (mul_pos hZ hU) hU2)
          (mul_le_mul_of_nonneg_left hV
            (mul_nonneg hZ.le hU.le))
      _ = _ := by
        field_simp [hU.ne', hZ.ne'] <;> ring

  have h3 :
      ‖r * (w - z) /
        (z * (z + r) * (w + r))‖ ≤
          2 * κ * H / Z := by
    simp only [Complex.norm_div, Complex.norm_mul]
    change
      ‖r‖ * H /
        (Z * ‖z + r‖ * ‖w + r‖) ≤ _
    calc
      _ ≤ (κ * U ^ 2 / 2 * H) /
          (Z * (U / 2) * (U / 2)) :=
        arc_div_le
          (mul_le_mul_of_nonneg_right hr' hH)
          (by positivity)
          (mul_pos (mul_pos hZ hU2) hU2)
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hW' hZ.le)
            hV hU2.le
            (mul_nonneg hZ.le hWp.le))
      _ = _ := by
        field_simp [hU.ne', hZ.ne'] <;> ring

  refine ⟨hz0, hw0, hzr0, hwr0, ?_, ?_⟩

  · unfold cauchyArcError
    exact (norm_sub_le _ _).trans
      (by linarith only [hA, hR])

  · rw [cauchyArcError_sub_eq
      hz0 hw0 hzr0 hwr0]
    calc
      _ ≤ ‖a * (w - z) /
              ((z + r) * (w + r)) -
            r * (w - z) /
              (z * w * (w + r))‖ +
          ‖r * (w - z) /
              (z * (z + r) * (w + r))‖ :=
        norm_sub_le _ _
      _ ≤
          (‖a * (w - z) /
              ((z + r) * (w + r))‖ +
            ‖r * (w - z) /
              (z * w * (w + r))‖) +
          ‖r * (w - z) /
              (z * (z + r) * (w + r))‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 4 * κ * H / Z +
          κ * H / Z + 2 * κ * H / Z :=
        add_le_add (add_le_add h1 h2) h3
      _ = _ := by
        change _ = 7 * κ * H / Z
        ring

/-- Local straight normal denominator, u=t-s. -/
@[expose] def cauchyArcNormalZ (u h : ℝ) : ℂ :=
  (u : ℂ) - (h : ℂ) * Complex.I

theorem cauchyArcNormalZ_sq_norm (u h : ℝ) :
    ‖cauchyArcNormalZ u h‖ ^ 2 =
      u ^ 2 + h ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cauchyArcNormalZ,
    Complex.mul_re, Complex.mul_im, pow_two]

theorem cauchyArcNormalZ_abs_le (u h : ℝ) :
    |u| ≤ ‖cauchyArcNormalZ u h‖ := by
  simpa [cauchyArcNormalZ, Complex.mul_re] using
    Complex.abs_re_le_norm (cauchyArcNormalZ u h)

theorem cauchyArcNormalZ_diff_norm (u h : ℝ) :
    ‖(u : ℂ) - cauchyArcNormalZ u h‖ = |h| := by
  have he :
      (u : ℂ) - cauchyArcNormalZ u h =
        (h : ℂ) * Complex.I := by
    unfold cauchyArcNormalZ
    ring
  rw [he, Complex.norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Requested short-arc bounds with all signs and
constants explicit. No geometric assumptions beyond
the supplied Taylor bounds are used. -/
theorem cauchyArcError_normal_bounds
    {κ u h : ℝ} {a r : ℂ}
    (hκ : 0 ≤ κ)
    (hu : u ≠ 0)
    (ha : ‖a‖ ≤ κ * |u|)
    (hr : ‖r‖ ≤ κ * u ^ 2 / 2)
    (hshort : κ * |u| ≤ 1) :
    let z := cauchyArcNormalZ u h
    z ≠ 0 ∧ z + r ≠ 0 ∧
      (u : ℂ) + r ≠ 0 ∧
      (1 + a) / (z + r) - 1 / z =
        cauchyArcError a r z ∧
      ‖cauchyArcError a r z‖ ≤ 3 * κ ∧
      ‖cauchyArcError a r z -
        cauchyArcError a r (u : ℂ)‖ ≤
          7 * κ * |h| / ‖z‖ := by

  dsimp only

  have hw : 0 < ‖(u : ℂ)‖ := by
    simpa only [Complex.norm_real,
      Real.norm_eq_abs] using abs_pos.mpr hu

  have hwz :
      ‖(u : ℂ)‖ ≤ ‖cauchyArcNormalZ u h‖ := by
    simpa only [Complex.norm_real,
      Real.norm_eq_abs] using
        cauchyArcNormalZ_abs_le u h

  have ha' : ‖a‖ ≤ κ * ‖(u : ℂ)‖ := by
    simpa only [Complex.norm_real,
      Real.norm_eq_abs] using ha

  have hr' :
      ‖r‖ ≤ κ * ‖(u : ℂ)‖ ^ 2 / 2 := by
    simpa only [Complex.norm_real,
      Real.norm_eq_abs, sq_abs] using hr

  have hs' : κ * ‖(u : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,
      Real.norm_eq_abs] using hshort

  obtain ⟨hz0, _, hzr0, hwr0, hb, hd⟩ :=
    cauchyArcError_bounds_of_norm_le
      hκ hw hwz ha' hr' hs'

  refine ⟨hz0, hzr0, hwr0,
    cauchyArcError_eq_sub hz0 hzr0,
    hb, ?_⟩

  simpa only [cauchyArcNormalZ_diff_norm] using hd

end Nuttall.DeficitI

