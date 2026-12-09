import Nuttall.LimitTwoMellinPhase
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A constant, strict base-phase gap on the entire imaginary ray,
including arbitrarily large height rather than only a compact block. -/
namespace Nuttall.LimitTwo

open Complex

/-- The physical x coordinate only alters the imaginary part of the
base phase on the imaginary axis. -/
theorem mellinBasePhase_real_on_positive_axis_all_x {y : ℝ} (hy : 0<y) (x : ℝ) :
    (mellinBasePhase ((y:ℂ)*Complex.I) x).re = Real.log y-Real.pi*y/8 := by
  have HE : mellinBasePhase ((y:ℂ)*Complex.I) x =
      mellinBasePhase ((y:ℂ)*Complex.I) 0+((y:ℂ)*Complex.I/4)*(x:ℂ) := by
    unfold mellinBasePhase
    push_cast
    ring
  rw [HE,Complex.add_re,mellinBasePhase_real_on_positive_axis hy]
  rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num]
  simp [Complex.mul_re,Complex.div_ofReal_re]

noncomputable def mellinAxialProfile (y : ℝ) : ℝ := Real.log y-Real.pi*y/8

private theorem mellinAxialProfile_le_of_right {u v : ℝ} (hu : mellinSaddleHeight≤u) (h : u≤v) :
    mellinAxialProfile v≤mellinAxialProfile u := by
  have hu₀ := mellinSaddleHeight_pos.trans_le hu
  have hv₀ := hu₀.trans_le h
  have HC := Real.log_le_sub_one_of_pos (div_pos hv₀ hu₀)
  rw [Real.log_div hv₀.ne' hu₀.ne'] at HC
  have E : v/u-1=(v-u)/u := by field_simp
  rw [E] at HC
  have HK : 1/u ≤ Real.pi/8 := by
    have J := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) mellinSaddleHeight_pos hu)
    apply J.trans_eq
    unfold mellinSaddleHeight
    field_simp [Real.pi_ne_zero]
  have HC' := mul_le_mul_of_nonneg_right HK (sub_nonneg.mpr h)
  unfold mellinAxialProfile
  rw [div_mul_eq_mul_div,one_mul] at HC'
  linarith only [HC,HC']

private theorem mellinAxialProfile_le_of_left {u v : ℝ} (hu₀ : 0<u) (h : u≤v)
    (hv : v≤mellinSaddleHeight) : mellinAxialProfile u≤mellinAxialProfile v := by
  have hv₀ := hu₀.trans_le h
  have HC := Real.log_le_sub_one_of_pos (div_pos hu₀ hv₀)
  rw [Real.log_div hu₀.ne' hv₀.ne'] at HC
  have E : u/v-1=(u-v)/v := by field_simp
  rw [E] at HC
  have HK : Real.pi/8 ≤ 1/v := by
    have J := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hv₀ hv)
    apply J.trans_eq'
    unfold mellinSaddleHeight
    field_simp [Real.pi_ne_zero]
  have HC' := mul_le_mul_of_nonpos_right HK (sub_nonpos.mpr h)
  unfold mellinAxialProfile
  rw [div_mul_eq_mul_div,one_mul] at HC'
  linarith only [HC,HC']

/-- Away from a fixed neighborhood of the upper saddle the base phase
has one uniform real deficit, on the full positive ray. -/
theorem mellinBasePhase_uniform_positive_axial_gap {δ : ℝ} (hδ : 0<δ)
    (hδ' : δ<mellinSaddleHeight) :
    ∃ κ : ℝ, 0<κ ∧ ∀ y > (0:ℝ), δ≤|y-mellinSaddleHeight| → ∀ x : ℝ,
        (mellinBasePhase ((y:ℂ)*Complex.I) x).re ≤
          (mellinBasePhase mellinBaseUpperSaddle 0).re-κ := by
  let k := mellinSaddleHeight
  have hk : 0<k := mellinSaddleHeight_pos
  let A := mellinAxialProfile k-mellinAxialProfile (k-δ)
  let B := mellinAxialProfile k-mellinAxialProfile (k+δ)
  have hA : 0<A := by
    have H := mellinBasePhase_real_lt_positive_axis_max (y:=k-δ)
      (sub_pos.mpr hδ') (by change k-δ≠k; linarith)
    rw [mellinBasePhase_real_on_positive_axis (sub_pos.mpr hδ')] at H
    change _ < (mellinBasePhase ((k:ℂ)*Complex.I) 0).re at H
    rw [mellinBasePhase_real_on_positive_axis hk] at H
    exact sub_pos.mpr H
  have hB : 0<B := by
    have H := mellinBasePhase_real_lt_positive_axis_max (y:=k+δ)
      (add_pos hk hδ) (by change k+δ≠k; linarith)
    rw [mellinBasePhase_real_on_positive_axis (add_pos hk hδ)] at H
    change _ < (mellinBasePhase ((k:ℂ)*Complex.I) 0).re at H
    rw [mellinBasePhase_real_on_positive_axis hk] at H
    exact sub_pos.mpr H
  refine ⟨min A B,lt_min hA hB,?_⟩
  intro y hy hY x
  change δ≤|y-k| at hY
  change (mellinBasePhase ((y:ℂ)*Complex.I) x).re ≤
    (mellinBasePhase ((k:ℂ)*Complex.I) 0).re-min A B
  rw [mellinBasePhase_real_on_positive_axis_all_x hy,mellinBasePhase_real_on_positive_axis hk]
  change mellinAxialProfile y≤mellinAxialProfile k-min A B
  rcases le_abs.mp hY with h | h
  · have HE := mellinAxialProfile_le_of_right (show k≤k+δ by linarith) (show k+δ≤y by linarith)
    have HB := min_le_right A B
    unfold B at HB
    linarith only [HE,HB]
  · have HE := mellinAxialProfile_le_of_left hy (show y≤k-δ by linarith) (show k-δ≤k by linarith)
    have HB := min_le_left A B
    unfold A at HB
    linarith only [HE,HB]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinBasePhase_uniform_positive_axial_gap
