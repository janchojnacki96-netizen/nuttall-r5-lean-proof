import Nuttall.SchurInterpolationMargin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semifield

namespace Nuttall

open Set

noncomputable def schurAngle (N j : ℕ) : ℝ := Real.pi*(j:ℝ)/(N:ℝ)

theorem schurAngle_cell {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    θ = schurAngle N N ∨ ∃ j < N, θ ∈ Icc (schurAngle N j) (schurAngle N (j+1)) := by
  let y := (N:ℝ)*θ/Real.pi
  let j := ⌊y⌋₊
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hy₀ : 0 ≤ y := div_nonneg (mul_nonneg hn.le hθ.1) Real.pi_pos.le
  have hpi := Real.pi_pos
  have hj₀ : (j:ℝ) ≤ y := Nat.floor_le hy₀
  have hj₁ : y < (j:ℝ)+1 := Nat.lt_floor_add_one y
  have hjN : y ≤ N := by
    apply (div_le_iff₀ hpi).2
    exact mul_le_mul_of_nonneg_left hθ.2 hn.le
  have hjN' : j ≤ N := by exact_mod_cast hj₀.trans hjN
  by_cases hj : j = N
  · left
    have H : y = (N:ℝ) := le_antisymm hjN (by simpa only [hj] using hj₀)
    have h := (div_eq_iff hpi.ne').1 H
    have θπ : θ = Real.pi := (mul_left_cancel₀ hn.ne' h)
    subst θ
    unfold schurAngle
    field_simp [hn.ne']
  · right
    refine ⟨j,lt_of_le_of_ne hjN' hj,?_⟩
    constructor
    · apply (div_le_iff₀ hn).2
      have H := (le_div_iff₀ hpi).1 hj₀
      simpa only [mul_comm] using H
    · apply (le_div_iff₀ hn).2
      have H := (div_lt_iff₀ hpi).1 hj₁
      simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using H.le

theorem schurAngle_cell_width {N : ℕ} (hN : 0 < N) (j : ℕ) :
    schurAngle N (j+1)-schurAngle N j = Real.pi/(N:ℝ) := by
  unfold schurAngle
  push_cast
  ring

/-- Uniform error on the angular lattice, in the same normalization as
the local interpolation estimate. -/
theorem schurAngular_samples_enclose {f f' f'' : ℝ → ℝ} {a b C : ℝ} {N : ℕ}
    (hN : 0 < N) (hC : 0 ≤ C) (hCont : Continuous f)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hff : ∀ x, HasDerivAt f' (f'' x) x)
    (hD : ∀ x, |f'' x| ≤ C)
    (hNodes : ∀ j ≤ N, a ≤ f (schurAngle N j) ∧ f (schurAngle N j) ≤ b)
    {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    a-C*(Real.pi/(N:ℝ))^2/8 ≤ f θ ∧ f θ ≤ b+C*(Real.pi/(N:ℝ))^2/8 := by
  have hE : 0 ≤ C*(Real.pi/(N:ℝ))^2/8 := by positivity
  rcases schurAngle_cell hN hθ with rfl | ⟨j,hj,hθ'⟩
  · exact ⟨(sub_le_self _ hE).trans (hNodes _ le_rfl).1,
      (hNodes _ le_rfl).2.trans (le_add_of_nonneg_right hE)⟩
  let l := schurAngle N j
  let u := schurAngle N (j+1)
  have hlu : l ≤ u := hθ'.1.trans hθ'.2
  have hL := hNodes j hj.le
  have hU := hNodes (j+1) (by omega)
  have hwidth : u-l = Real.pi/(N:ℝ) := schurAngle_cell_width hN j
  constructor
  · rw [← hwidth]
    exact affine_cell_lower_of_secondDeriv_le hlu hC hCont.continuousOn
      (fun x _ => hf x) (fun x _ => hff x) (fun x _ => (le_abs_self _).trans (hD x))
      hL.1 hU.1 θ hθ'
  · have H :=
      affine_cell_lower_of_secondDeriv_le (f:=fun x => -f x)
        (f':=fun x => -f' x) (f'':=fun x => -f'' x) (C:= -b)
        hlu hC hCont.neg.continuousOn
        (fun x _ => (hf x).neg) (fun x _ => (hff x).neg)
        (fun x _ => (neg_le_abs _).trans (hD x)) (neg_le_neg hL.2) (neg_le_neg hU.2) θ hθ'
    rw [hwidth] at H
    linarith only [H]

#print axioms schurAngle_cell
#print axioms schurAngular_samples_enclose

end Nuttall
