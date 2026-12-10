import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Parameter construction for the scaling in §§4–5. -/
namespace Nuttall.DeficitI
open Set
noncomputable section

/-- Existence and uniqueness on the positive branch, including arbitrarily small arguments. -/
theorem existsUnique_pos_mul_exp {x : ℝ} (hx : 0 < x) :
    ∃! w : ℝ, 0 < w ∧ w * Real.exp w = x := by
  let f (w : ℝ) := w * Real.exp w
  have hf : Continuous f := continuous_id.mul Real.continuous_exp
  have hbound : x ∈ Icc (f 0) (f x) :=
    ⟨by simpa [f] using hx.le, by
      simpa [f] using mul_le_mul_of_nonneg_left (Real.one_le_exp hx.le) hx.le⟩
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hx.le hf.continuousOn hbound
  have hw' : 0 < w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [f] at he; linarith)
  have hm : StrictMonoOn f (Ioi 0) := by
    intro a ha b hb hab
    exact (mul_lt_mul_of_pos_right hab (Real.exp_pos a)).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab.le) (le_of_lt hb))
  exact ⟨w, ⟨hw',he⟩, fun y hy => hm.injOn hy.1 hw' (hy.2.trans he.symm)⟩

/-- The Lambert parameter with the normalization from the original physical variables. -/
def mellinW (q : ℕ) (X : ℝ) (hq : 0 < q) (hX : 0 < X) : ℝ :=
  (existsUnique_pos_mul_exp (x := Real.exp (5/4) * q / (4*X)) (by positivity)).exists.choose

theorem mellinW_spec {q : ℕ} {X : ℝ} (hq : 0 < q) (hX : 0 < X) :
    0 < mellinW q X hq hX ∧
    mellinW q X hq hX * Real.exp (mellinW q X hq hX) = Real.exp (5/4) * q / (4*X) :=
  (existsUnique_pos_mul_exp (x := Real.exp (5/4) * q / (4*X)) (by positivity)).exists.choose_spec

theorem mellinW_log_scale {q : ℕ} {X : ℝ} (hq : 0 < q) (hX : 0 < X) :
    let ε := (mellinW q X hq hX)⁻¹
    ε * Real.log ((q:ℝ) * ε / X) = 1 + (Real.log 4 - 5/4)*ε := by
  let w := mellinW q X hq hX
  obtain ⟨hw,he⟩ := mellinW_spec hq hX
  change w * Real.exp w = _ at he
  change 0 < w at hw
  have h : (q:ℝ)*w⁻¹ / X = 4 * Real.exp w / Real.exp (5/4) := by
    field_simp [hw.ne',hX.ne',Real.exp_ne_zero] at he ⊢
    linarith
  change w⁻¹ * Real.log ((q:ℝ)*w⁻¹ / X) = _
  rw [h, Real.log_div (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  change w⁻¹ * _ = 1 + _ * w⁻¹
  field_simp
  <;> ring

end
end Nuttall.DeficitI

