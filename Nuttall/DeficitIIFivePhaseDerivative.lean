import Nuttall.DeficitIIFivePhaseCover
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tempo §9: a real lifted derivative estimate implies the five phase
representative estimates. No complex principal argument is used. -/

namespace Nuttall.DeficitII

noncomputable section

local notation "B" => (2 * Real.log 2)

/-- Rotate by the starting phase and reflect, so the ideal increment is
positive. `lstart` is the left endpoint of the five-point grid. -/
def fivePhaseRaw (phase : ℝ → ℝ) (lstart q : ℝ) (j : Fin 5) : ℝ :=
  phase lstart - phase (lstart + (j.val : ℝ) / q)

/-- Fixed, index-dependent reduction, not a principal-argument operation. -/
def fivePhaseReduction (j : Fin 5) : ℝ :=
  if j.val < 3 then 0 else 2 * Real.pi

/-- Representatives in exactly the same physical indexing as D1. -/
def fivePhaseActualRep (phase : ℝ → ℝ) (lstart q : ℝ) (j : Fin 5) : ℝ :=
  fivePhaseRaw phase lstart q j - fivePhaseReduction j

theorem fivePhaseRep_eq_raw_sub_reduction (j : Fin 5) :
    fivePhaseRep j = 2 * B * (j.val : ℝ) - fivePhaseReduction j := by
  fin_cases j <;> norm_num [fivePhaseRep, fivePhaseReduction] <;> ring

/-- The sharper, index-dependent bound obtained by applying the mean value
inequality to the corrected phase. Only derivatives within the grid interval
are required. -/
theorem fivePhase_derivative_to_raw
    (phase phase' : ℝ → ℝ) (lstart q C eps0 : ℝ) (hq : 0 < q)
    (hderiv : ∀ t ∈ Set.Icc lstart (lstart + 4 / q),
      HasDerivWithinAt phase (phase' t) (Set.Icc lstart (lstart + 4 / q)) t)
    (herror : ∀ t ∈ Set.Icc lstart (lstart + 4 / q),
      |phase' t + 2 * B * q| ≤ C * q * eps0) (j : Fin 5) :
    |fivePhaseRaw phase lstart q j - 2 * B * (j.val : ℝ)| ≤
      (j.val : ℝ) * C * eps0 := by
  let G : ℝ → ℝ := fun t => phase t + (2 * B * q) * t
  have hG : ∀ t ∈ Set.Icc lstart (lstart + 4 / q),
      HasDerivWithinAt G (phase' t + 2 * B * q)
        (Set.Icc lstart (lstart + 4 / q)) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ => (2 * B * q) * u)
        (2 * B * q) t := hasDerivAt_const_mul (2 * B * q)
    change HasDerivWithinAt (phase + fun u : ℝ => (2 * B * q) * u)
      (phase' t + 2 * B * q) (Set.Icc lstart (lstart + 4 / q)) t
    exact (hderiv t ht).add hlin.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico lstart (lstart + 4 / q),
      ‖phase' t + 2 * B * q‖ ≤ C * q * eps0 := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact herror t ⟨ht.1, le_of_lt ht.2⟩
  have hj4 : (j.val : ℝ) ≤ 4 := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt : j.val ≤ 4)
  have hj0 : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hjmem : lstart + (j.val : ℝ) / q ∈ Set.Icc lstart (lstart + 4 / q) :=
    ⟨le_add_of_nonneg_right (div_nonneg hj0 hq.le),
      by linarith only [div_le_div_of_nonneg_right hj4 hq.le]⟩
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := G) (f' := fun t => phase' t + 2 * B * q)
    (C := C * q * eps0) hG hbound _ hjmem
  have hscale : q * ((j.val : ℝ) / q) = (j.val : ℝ) := by
    field_simp [ne_of_gt hq] <;> ring
  have hdiff : G (lstart + (j.val : ℝ) / q) - G lstart =
      -(fivePhaseRaw phase lstart q j - 2 * B * (j.val : ℝ)) := by
    calc
      _ = -(fivePhaseRaw phase lstart q j -
          2 * B * (q * ((j.val : ℝ) / q))) := by
        dsimp [G, fivePhaseRaw]
        ring
      _ = _ := by rw [hscale]
  have hrhs : C * q * eps0 * (lstart + (j.val : ℝ) / q - lstart) =
      (j.val : ℝ) * C * eps0 := by
    calc
      _ = (q * ((j.val : ℝ) / q)) * C * eps0 := by ring
      _ = _ := by rw [hscale]
  rw [Real.norm_eq_abs, hdiff, abs_neg, hrhs] at hmv
  exact hmv

/-- Both the fixed index-dependent reduction and the common seam lift leave
the representative error unchanged, with the very same physical index. -/
theorem fivePhase_lift_error_eq (phase : ℝ → ℝ) (lstart q : ℝ)
    (j : Fin 5) (wrap : Bool) :
    |fivePhaseLift (fivePhaseActualRep phase lstart q) j wrap -
      fivePhaseLift fivePhaseRep j wrap| =
      |fivePhaseRaw phase lstart q j - 2 * B * (j.val : ℝ)| := by
  have hideal := fivePhaseRep_eq_raw_sub_reduction j
  have hdiff : fivePhaseLift (fivePhaseActualRep phase lstart q) j wrap -
      fivePhaseLift fivePhaseRep j wrap =
      fivePhaseRaw phase lstart q j - 2 * B * (j.val : ℝ) := by
    cases wrap <;> simp only [fivePhaseLift, fivePhaseActualRep, hideal] <;> ring
  rw [hdiff]

/-- Uniform D2 output. The same estimate works for either seam lift, so D1
can choose a witness without any new selection after reduction. -/
theorem fivePhase_derivative_to_representatives
    (phase phase' : ℝ → ℝ) (lstart q C eps0 : ℝ) (hq : 0 < q)
    (hC : 0 ≤ C) (heps : 0 ≤ eps0)
    (hderiv : ∀ t ∈ Set.Icc lstart (lstart + 4 / q),
      HasDerivWithinAt phase (phase' t) (Set.Icc lstart (lstart + 4 / q)) t)
    (herror : ∀ t ∈ Set.Icc lstart (lstart + 4 / q),
      |phase' t + 2 * B * q| ≤ C * q * eps0) (j : Fin 5) (wrap : Bool) :
    |fivePhaseLift (fivePhaseActualRep phase lstart q) j wrap -
      fivePhaseLift fivePhaseRep j wrap| ≤ 4 * C * eps0 := by
  rw [fivePhase_lift_error_eq]
  have hj4 : (j.val : ℝ) ≤ 4 := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt : j.val ≤ 4)
  calc
    _ ≤ (j.val : ℝ) * C * eps0 :=
      fivePhase_derivative_to_raw phase phase' lstart q C eps0 hq hderiv herror j
    _ ≤ 4 * C * eps0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj4 hC) heps

end

end Nuttall.DeficitII
