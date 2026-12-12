import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The two angular branches adjacent
to the negative real ray. -/
def lensAngle (upper : Bool) (α : ℝ) : ℝ :=
  if upper then Real.pi-α else -(Real.pi-α)

/-- Both actual argument intervals.
The negative ray itself is excluded. -/
theorem lens_angle_ranges
    (α : ℝ)
    (ha : 0 < α)
    (hb : α ≤ Real.pi/3) :

    (lensAngle true α ∈
      Set.Ico (2*Real.pi/3) Real.pi) ∧

    (lensAngle false α ∈
      Set.Ioc (-Real.pi) (-(2*Real.pi/3))) := by

  constructor

  · change
      2*Real.pi/3 ≤ Real.pi-α ∧
        Real.pi-α < Real.pi

    constructor <;> linarith

  · change
      -Real.pi < -(Real.pi-α) ∧
        -(Real.pi-α) ≤ -(2*Real.pi/3)

    constructor <;> linarith

/-- Both branches give the same cosine,
with the required negative sign. -/
theorem lens_angle_cos
    (upper : Bool) (α : ℝ) :

    Real.cos (lensAngle upper α * (3/2)) =
      -Real.sin (3*α/2) := by

  have H :
      Real.cos ((Real.pi-α)*(3/2)) =
        -Real.sin (3*α/2) := by

    rw [show
      (Real.pi-α)*(3/2) =
        (Real.pi/2-3*α/2)+Real.pi by ring,

      Real.cos_add_pi,
      Real.cos_pi_div_two_sub]

  cases upper
  · change Real.cos ((-(Real.pi-α))*(3/2)) = _
    rw [neg_mul, Real.cos_neg]
    exact H
  · exact H

/-- Exact phase formula for the actual
principal power in either angular branch.

The local chart identity remains explicit. -/
theorem lens_phase_re
    (l φ : ℂ)
    (upper : Bool) (α : ℝ)

    (harg : l.arg = lensAngle upper α)

    (hφ : φ =
      -(4/3 : ℂ)*l^(3/2 : ℂ)) :

    φ.re =
      (4/3 : ℝ)*‖l‖^(3/2 : ℝ) *
        Real.sin (3*α/2) := by

  have h3 :
      (3/2 : ℂ) =
        ((3/2 : ℝ) : ℂ) := by
    norm_num

  have h4 :
      -(4/3 : ℂ) =
        ((-(4/3 : ℝ)) : ℂ) := by
    norm_num

  rw [hφ, h3, h4,
    Complex.cpow_ofReal, harg]

  simp only [
    Complex.add_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re,
    Complex.mul_re,
    Complex.ofReal_im,
    Complex.I_re,
    Complex.I_im,
    mul_zero, zero_mul, neg_zero, sub_zero, add_zero,
    lens_angle_cos]

  ring

/-- The common positive phase constant. -/
def lensPhaseConstant (c₁ C₁ : ℝ) : ℝ :=
  (4/3)*c₁*Real.sqrt C₁

theorem lensPhaseConstant_pos
    (c₁ C₁ : ℝ)
    (hc : 0 < c₁)
    (hC : 0 < C₁) :
    0 < lensPhaseConstant c₁ C₁ := by

  unfold lensPhaseConstant
  positivity

private theorem three_halves_eq
    (r : ℝ) (hr : 0 < r) :
    r^(3/2 : ℝ) = r*Real.sqrt r := by

  calc
    _ = r^(1 : ℝ)*r^(1/2 : ℝ) := by
      rw [← Real.rpow_add hr]
      norm_num

    _ = _ := by
      rw [Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Main quantitative endpoint estimate.

No global lens geometry is assumed.
The radius and angular hypotheses refer
to one actual point in the local chart. -/
theorem lens_phase_lower
    (l φ : ℂ)
    (upper : Bool)
    (α ρ c₁ C₁ : ℝ)

    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hC : 0 < C₁)

    (hradius : C₁*ρ ≤ ‖l‖)

    (ha :
      Real.arcsin (c₁*ρ/‖l‖) ≤ α)

    (hb : α ≤ Real.pi/3)

    (harg : l.arg = lensAngle upper α)

    (hφ : φ =
      -(4/3 : ℂ)*l^(3/2 : ℂ)) :

    lensPhaseConstant c₁ C₁ *
      ρ^(3/2 : ℝ) ≤ φ.re := by

  let r : ℝ := ‖l‖

  have hr : 0 < r :=
    (mul_pos hC hρ).trans_le hradius

  have hx : 0 < c₁*ρ/r :=
    div_pos (mul_pos hc hρ) hr

  -- A ratio above one is incompatible
  -- with the given angular interval.
  have hx₁ : c₁*ρ/r ≤ 1 := by

    by_contra! h

    have H :=
      Real.arcsin_le_arcsin h.le

    rw [Real.arcsin_one] at H

    linarith [Real.pi_pos]

  have hα : 0 < α :=
    (Real.arcsin_pos.mpr hx).trans_le ha

  have hsin :
      c₁*ρ/r ≤ Real.sin (3*α/2) := by

    calc
      _ = Real.sin
          (Real.arcsin (c₁*ρ/r)) := by

        rw [Real.sin_arcsin
          (by linarith : -1 ≤ c₁*ρ/r)
          hx₁]

      _ ≤ _ :=

        Real.sin_le_sin_of_le_of_le_pi_div_two
          (Real.neg_pi_div_two_le_arcsin _)
          (by linarith : 3*α/2 ≤ Real.pi/2)
          (by linarith : Real.arcsin
            (c₁*ρ/r) ≤ 3*α/2)

  have hs :
      Real.sqrt (C₁*ρ) ≤ Real.sqrt r :=
    Real.sqrt_le_sqrt hradius

  rw [lens_phase_re l φ upper α harg hφ]

  change
    lensPhaseConstant c₁ C₁ *
      ρ^(3/2 : ℝ) ≤
    (4/3 : ℝ)*r^(3/2 : ℝ)*
      Real.sin (3*α/2)

  calc
    _ = (4/3 : ℝ)*c₁*ρ *
          Real.sqrt (C₁*ρ) := by

      unfold lensPhaseConstant

      rw [three_halves_eq ρ hρ,
        Real.sqrt_mul hC.le]

      ring

    _ ≤ (4/3 : ℝ)*c₁*ρ*Real.sqrt r :=

      mul_le_mul_of_nonneg_left
        hs (by positivity)

    _ = (4/3 : ℝ)*r^(3/2 : ℝ)*
          (c₁*ρ/r) := by

      rw [three_halves_eq r hr]

      field_simp [hr.ne'] <;> ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        hsin (by positivity)

/-! Angular interpolation in the local chart. -/

/-- t=0: original oblique ray.
t=1: parallel edge in the local chart.

Any supplied cutoff with values in [0,1]
can be used as t. -/
def lensBlend (ρ c₁ r t : ℝ) : ℝ :=
  (1-t)*(Real.pi/3) +
    t*Real.arcsin (c₁*ρ/r)

@[simp]
theorem lensBlend_zero (ρ c₁ r : ℝ) :
    lensBlend ρ c₁ r 0 = Real.pi/3 := by

  simp [lensBlend]

@[simp]
theorem lensBlend_one (ρ c₁ r : ℝ) :
    lensBlend ρ c₁ r 1 =
      Real.arcsin (c₁*ρ/r) := by

  simp [lensBlend]

/-- A concrete sufficient choice of the
parallel displacement is 2*c₁ ≤ C₁.

Convex interpolation preserves the entire
required angular interval. -/
theorem lensBlend_bounds
    (ρ c₁ C₁ r t : ℝ)

    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hC : 0 < C₁)

    (hsmall : 2*c₁ ≤ C₁)
    (hradius : C₁*ρ ≤ r)

    (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :

    0 < Real.arcsin (c₁*ρ/r) ∧

    Real.arcsin (c₁*ρ/r) ≤
      lensBlend ρ c₁ r t ∧

    lensBlend ρ c₁ r t ≤ Real.pi/3 := by

  have hr : 0 < r :=
    (mul_pos hC hρ).trans_le hradius

  have hx : 0 < c₁*ρ/r :=
    div_pos (mul_pos hc hρ) hr

  have hx₂ : c₁*ρ/r ≤ 1/2 := by

    apply (div_le_iff₀ hr).2

    have H :=
      mul_le_mul_of_nonneg_right
        hsmall hρ.le

    linarith

  let β := Real.arcsin (c₁*ρ/r)

  have hβ : 0 < β :=
    Real.arcsin_pos.mpr hx

  have hhalf :
      Real.arcsin (1/2 : ℝ) =
        Real.pi/6 := by

    calc
      _ = Real.arcsin
          (Real.sin (Real.pi/6)) := by
        rw [Real.sin_pi_div_six]

      _ = _ :=
        Real.arcsin_sin
          (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])

  have hβupper : β ≤ Real.pi/3 := by

    calc
      _ ≤ Real.arcsin (1/2 : ℝ) :=
        Real.arcsin_le_arcsin hx₂

      _ = Real.pi/6 := hhalf

      _ ≤ _ := by linarith [Real.pi_pos]

  refine ⟨hβ, ?_, ?_⟩

  · change β ≤ (1-t)*(Real.pi/3)+t*β

    calc
      β = (1-t)*β+t*β := by ring

      _ ≤ _ :=
        add_le_add (mul_le_mul_of_nonneg_left hβupper (sub_nonneg.mpr ht₁)) le_rfl

  · change (1-t)*(Real.pi/3)+t*β ≤
      Real.pi/3

    calc
      _ ≤ (1-t)*(Real.pi/3) +
            t*(Real.pi/3) :=

        add_le_add le_rfl (mul_le_mul_of_nonneg_left hβupper ht₀)

      _ = _ := by ring

/-- The actual two polar points in the chart. -/
def lensPoint (r : ℝ) (upper : Bool)
    (α : ℝ) : ℂ :=

  (r : ℂ) *
    ((Real.cos (lensAngle upper α) : ℂ) +
      (Real.sin (lensAngle upper α) : ℂ) *
        Complex.I)

theorem lensPoint_norm
    (r : ℝ) (upper : Bool) (α : ℝ)
    (hr : 0 ≤ r) :

    ‖lensPoint r upper α‖ = r := by

  rw [lensPoint, norm_mul,
    Complex.norm_of_nonneg hr, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.norm_cos_add_sin_mul_I,
    mul_one]

theorem lensPoint_arg
    (r : ℝ) (upper : Bool) (α : ℝ)
    (hr : 0 < r)
    (ha : 0 < α)
    (hb : α ≤ Real.pi/3) :

    (lensPoint r upper α).arg =
      lensAngle upper α := by

  rw [lensPoint, Complex.ofReal_cos, Complex.ofReal_sin]
  apply Complex.arg_mul_cos_add_sin_mul_I hr

  cases upper <;>
    simp only [lensAngle, Bool.false_eq_true,
      if_false, if_true, Set.mem_Ioc] <;>
    constructor <;>
    linarith [Real.pi_pos]

/-- Full interpolated phase estimate.

The cutoff need not be constructed here.
The conclusion holds throughout its range,
including both transition endpoints. -/
theorem lens_interpolated_phase_lower
    (ρ c₁ C₁ r t : ℝ)
    (upper : Bool) (φ : ℂ)

    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hC : 0 < C₁)
    (hsmall : 2*c₁ ≤ C₁)
    (hradius : C₁*ρ ≤ r)

    (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1)

    (hφ : φ =
      -(4/3 : ℂ) *
        (lensPoint r upper
          (lensBlend ρ c₁ r t))^(3/2 : ℂ)) :

    lensPhaseConstant c₁ C₁ *
      ρ^(3/2 : ℝ) ≤ φ.re := by

  obtain ⟨hβ, ha, hb⟩ :=
    lensBlend_bounds
      ρ c₁ C₁ r t
      hρ hc hC hsmall hradius ht₀ ht₁

  have hr : 0 < r :=
    (mul_pos hC hρ).trans_le hradius

  let α := lensBlend ρ c₁ r t
  let l := lensPoint r upper α

  have hn : ‖l‖ = r :=
    lensPoint_norm r upper α hr.le

  have harg : l.arg = lensAngle upper α :=
    lensPoint_arg r upper α
      hr (hβ.trans_le ha) hb

  apply lens_phase_lower
    l φ upper α ρ c₁ C₁
    hρ hc hC

  · rw [hn]
    exact hradius

  · rw [hn]
    exact ha

  · exact hb

  · exact harg

  · exact hφ

end

end Nuttall.DeficitI.LensEndpointAngles

#print axioms Nuttall.DeficitI.LensEndpointAngles.lens_angle_ranges
#print axioms Nuttall.DeficitI.LensEndpointAngles.lens_phase_re
#print axioms Nuttall.DeficitI.LensEndpointAngles.lens_phase_lower
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensBlend_bounds
#print axioms Nuttall.DeficitI.LensEndpointAngles.lensPoint_arg
#print axioms Nuttall.DeficitI.LensEndpointAngles.lens_interpolated_phase_lower

