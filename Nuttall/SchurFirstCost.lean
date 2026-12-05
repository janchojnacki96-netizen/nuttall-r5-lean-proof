import Nuttall.ShiftScalarFirstTerm
import Nuttall.ShiftSchurFirstColumn
import Mathlib.Data.Rat.Floor

namespace Nuttall

open scoped Matrix.Norms.L2Operator

def schurCeilUnits (D : ℕ) (Q : ℚ) : ℕ := ⌈(D:ℚ)*Q⌉₊

def schurSqrtUnits (D : ℕ) (Q : ℚ) : ℕ := (⌈(D:ℚ)^2*Q⌉₊ : ℕ).sqrt+1

theorem le_schurCeilUnits {D : ℕ} (hD : 0 < D) (Q : ℚ) :
    (Q:ℝ) ≤ (schurCeilUnits D Q:ℝ)/D := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).2
  rw [mul_comm]
  simpa only [schurCeilUnits,Rat.cast_mul,Rat.cast_natCast] using
    (Rat.cast_le_natCast (K:=ℝ)).2 (Nat.le_ceil ((D:ℚ)*Q))

theorem sqrt_le_schurSqrtUnits {D : ℕ} (hD : 0 < D) (Q : ℚ) :
    Real.sqrt (Q:ℝ) ≤ (schurSqrtUnits D Q:ℝ)/D := by
  let Z : ℕ := ⌈(D:ℚ)^2*Q⌉₊
  let U := Z.sqrt+1
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  have hZ : (D:ℝ)^2*(Q:ℝ) ≤ (Z:ℝ) := by
    have H : Rat.cast ((D:ℚ)^2*Q) ≤ (Z:ℝ) :=
      (Rat.cast_le_natCast (K:=ℝ)).2 (Nat.le_ceil ((D:ℚ)^2*Q))
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using H
  have hU : (Z:ℝ) ≤ (U:ℝ)^2 := by
    simpa only [Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).2 (Nat.lt_succ_sqrt' Z).le
  change (Q:ℝ) ≤ ((U:ℝ)/D)^2
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hD' _)).2
  rw [mul_comm]
  exact hZ.trans hU

/-- All input dimensions are inclusive bounds, and B is an upper bound
on u in units of 1/D. -/
def schurFirstErrUnits (D R B : ℕ) : ℕ :=
  schurCeilUnits D (((B:ℚ)/D)*(1/(2*(R:ℚ)-1)+
    ((schurSqrtUnits D ((3141593/1000000:ℚ)/(2*(R:ℚ)-1)):ℚ)/D)/2))

def schurFirstCouplingUnits (D R S B : ℕ) : ℕ :=
  let v := schurSqrtUnits D ((3141593/1000000:ℚ)*(2*(S:ℚ)-1)/32)
  let a := schurSqrtUnits D ((v:ℚ)/D)
  schurCeilUnits D (((B:ℚ)/D)/(2*(R:ℚ)-1)*((a:ℚ)/D))

theorem schur_firstNorm_le_units {D R B l : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hRl : R ≤ l+1) {u : ℝ} (hu : 0 ≤ u) (hub : u ≤ (B:ℝ)/D) :
    ‖realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))-1‖ ≤
      (schurFirstErrUnits D R B:ℝ)/D := by
  let z : ℝ := 2*(R:ℝ)-1
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR₀ : 0 < z := by dsimp [z]; linarith
  have hR₁ : z ≤ ((2*l:ℕ):ℝ)+1 := by
    have H : (R:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hRl
    dsimp [z]
    push_cast
    linarith
  have h := norm_firstScalarCorrected_term_le (r:=z) (by omega : 2*(l+1-1) ≤ 2*l) hR₀ hR₁ hu hub
  let a := schurSqrtUnits D ((3141593/1000000:ℚ)/(2*(R:ℚ)-1))
  have hpi : Real.pi ≤ (3141593/1000000:ℝ) := by
    convert Real.pi_lt_d6.le using 1 <;> norm_num
  have ha : Real.sqrt (Real.pi/z) ≤ (a:ℝ)/D := by
    apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hpi hR₀.le)).trans
    have H := sqrt_le_schurSqrtUnits hD ((3141593/1000000:ℚ)/(2*(R:ℚ)-1))
    push_cast at H
    exact H
  calc
    _ ≤ _ := h
    _ ≤ ((B:ℝ)/D)*(1/z+((a:ℝ)/D)/2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right ha (by norm_num))) (by positivity)
    _ ≤ _ := by
      have H := le_schurCeilUnits hD (((B:ℚ)/D)*(1/(2*(R:ℚ)-1)+((a:ℚ)/D)/2))
      push_cast at H
      exact H

theorem schur_firstCoupling_le_units {D R S B l : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hRl : R ≤ l+1) (hlS : l+1 ≤ S) {u : ℝ} (hu : 0 ≤ u) (hub : u ≤ (B:ℝ)/D) :
    (u/((2:ℝ)*l+1))*Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32)) ≤
      (schurFirstCouplingUnits D R S B:ℝ)/D := by
  let v := schurSqrtUnits D ((3141593/1000000:ℚ)*(2*(S:ℚ)-1)/32)
  let a := schurSqrtUnits D ((v:ℚ)/D)
  have hlo : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hRl' : (R:ℝ) ≤ (l:ℝ)+1 := by exact_mod_cast hRl
  have hlS' : (l:ℝ)+1 ≤ (S:ℝ) := by exact_mod_cast hlS
  have hR₀ : 0 < 2*(R:ℝ)-1 := by linarith
  have hpi : Real.pi ≤ (3141593/1000000:ℝ) := by
    convert Real.pi_lt_d6.le using 1 <;> norm_num
  have huN : u/((2:ℝ)*l+1) ≤ ((B:ℝ)/D)/(2*(R:ℝ)-1) :=
    div_le_div₀ (by positivity) hub (by linarith) (by linarith)
  have hInner : Real.pi*((2:ℝ)*l+1)/32 ≤ (3141593/1000000:ℝ)*(2*(S:ℝ)-1)/32 := by
    refine div_le_div_of_nonneg_right (mul_le_mul hpi (by linarith)
      (by positivity) (by norm_num)) (by norm_num)
  have hV : Real.sqrt (Real.pi*((2:ℝ)*l+1)/32) ≤ (v:ℝ)/D := by
    apply (Real.sqrt_le_sqrt hInner).trans
    have H := sqrt_le_schurSqrtUnits hD ((3141593/1000000:ℚ)*(2*(S:ℚ)-1)/32)
    push_cast at H
    exact H
  have hA : Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32)) ≤ (a:ℝ)/D := by
    apply (Real.sqrt_le_sqrt hV).trans
    have H := sqrt_le_schurSqrtUnits hD ((v:ℚ)/D)
    push_cast at H
    exact H
  refine (mul_le_mul huN hA (Real.sqrt_nonneg _) (div_nonneg (by positivity) hR₀.le)).trans ?_
  have H := le_schurCeilUnits hD (((B:ℚ)/D)/(2*(R:ℚ)-1)*((a:ℚ)/D))
  push_cast at H
  exact H

#print axioms schur_firstNorm_le_units
#print axioms schur_firstCoupling_le_units

end Nuttall
