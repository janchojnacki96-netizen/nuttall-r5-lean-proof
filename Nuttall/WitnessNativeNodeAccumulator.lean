import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

/-- GMP uses two integer divisions: floor for power propagation and
truncation to zero for the first odd coefficient. Both error bounds
are in grid units and remain true at negative numerators. -/
theorem witness_native_floor_error (a b : ℤ) (hb : 0 < b) :
    |((a/b:ℤ):ℝ)-(a:ℝ)/(b:ℝ)| ≤ 1 := by
  have hb' : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have h₀ : (0:ℝ) ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have h₁ : ((a%b:ℤ):ℝ) ≤ (b:ℝ) := by exact_mod_cast (Int.emod_lt_of_pos a hb).le
  have h₂ : ((a/b:ℤ):ℝ)*(b:ℝ)+((a%b:ℤ):ℝ) = (a:ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod a b
  rw [show ((a/b:ℤ):ℝ)-(a:ℝ)/(b:ℝ) = -((a%b:ℤ):ℝ)/(b:ℝ) by
    field_simp [hb'.ne']; linarith only [h₂], abs_div,abs_neg,abs_of_nonneg h₀,abs_of_pos hb']
  exact (div_le_one hb').mpr h₁

theorem witness_native_trunc_error (a b : ℤ) (hb : 0 < b) :
    |((a.tdiv b:ℤ):ℝ)-(a:ℝ)/(b:ℝ)| ≤ 1 := by
  have hb' : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have h₀ : -(b:ℝ) ≤ (a.tmod b:ℝ) := by exact_mod_cast (Int.lt_tmod_of_pos a hb).le
  have h₁ : (a.tmod b:ℝ) ≤ (b:ℝ) := by exact_mod_cast (Int.tmod_lt_of_pos a hb).le
  have h₂ : (a.tdiv b:ℝ)*(b:ℝ)+(a.tmod b:ℝ) = (a:ℝ) := by
    exact_mod_cast Int.tdiv_mul_add_tmod a b
  rw [show (a.tdiv b:ℝ)-(a:ℝ)/(b:ℝ) = -(a.tmod b:ℝ)/(b:ℝ) by
    field_simp [hb'.ne']; linarith only [h₂], abs_div,abs_neg,abs_of_pos hb']
  exact (div_le_one hb').mpr (abs_le.mpr ⟨h₀,h₁⟩)

/-- Two-step factorial propagation in the native positive-moment
loop. `odd` is zero or one and selects the parity of the initial seed. -/
def witnessNativePropagate (num den seed : ℤ) (odd : ℕ) : ℕ → ℤ
  | 0 => seed
  | k+1 =>
      witnessNativePropagate num den seed odd k * num^2 /
        (den^2 * (2*(k:ℤ)+(odd:ℤ)+1) * (2*(k:ℤ)+(odd:ℤ)+2))

def witnessNativeNodeFromSeeds (j : ℕ) (num den e o : ℤ) (s : ℕ) : ℤ :=
  if j=0 then (if s=0 then e/2 else 0)
  else if s%2=0 then witnessNativePropagate num den e 0 (s/2)
  else witnessNativePropagate num den o 1 (s/2)

/-- The endpoint mesh uses evenness to pair two equal masses. The
first odd coefficient uses truncation toward zero, not floor. -/
def witnessNativeOriginNode (D den mass weight : ℤ) (j s : ℕ) : ℤ :=
  let num : ℤ := 3*(j:ℤ)
  let odd := (((mass*weight)/D)*num).tdiv den
  witnessNativeNodeFromSeeds j num den mass odd s

/-- The shifted mesh has independently sampled masses on each
side; combine their half-weighted values before propagating. -/
def witnessNativeShiftedNode (D den pos neg weight : ℤ) (j s : ℕ) : ℤ :=
  if j=0 then (if s=0 then pos/2 else 0)
  else
    let num : ℤ := 3*(j:ℤ)
    let plus := pos*(D+weight)/(2*D)
    let minus := neg*(D-weight)/(2*D)
    witnessNativeNodeFromSeeds j num den (plus+minus) (((plus-minus)*num).tdiv den) s

def witnessNativePositiveSum (N s : ℕ) (node : ℕ → ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (N/2), node j s

#print axioms witness_native_floor_error
#print axioms witness_native_trunc_error

end Nuttall
