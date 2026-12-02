import Nuttall.SchurVWindow
import Nuttall.SchurAngularLattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Nuttall

open Set

theorem schurVLow_pos {K : ℕ} (hK : 2 ≤ K) : 0 < schurVLow K := by
  unfold schurVLow
  have H := Real.log_pos (show (1:ℝ) < (K:ℝ)+1 by
    have H : (2:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
    linarith)
  positivity

theorem schurVLow_lt_high {K : ℕ} (hK : 2 ≤ K) : schurVLow K < schurVHigh K := by
  have hK' : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hlo := Real.log_pos hK'
  have hL : Real.log (K:ℝ) < Real.log ((K:ℝ)+1) :=
    Real.log_lt_log (by linarith) (by linarith)
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hL hlo.le (by decide : (2:ℕ) ≠ 0))

theorem schurV_quarter_order {a b : ℝ} (hab : a < b) {p : ℕ} (hp : p < 4) :
    a ≤ schurVQuarter a b p ∧ schurVQuarter a b p < schurVQuarter a b (p+1) ∧
        schurVQuarter a b (p+1) ≤ b := by
  have hP : (p:ℝ)+1 ≤ 4 := by exact_mod_cast (show p+1 ≤ 4 by omega)
  have hstep : (p:ℝ)/4 < ((p:ℝ)+1)/4 := by linarith
  simp only [schurVQuarter,Nat.cast_add,Nat.cast_one]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_left hstep (sub_pos.mpr hab)) _
  · nlinarith only [mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hab.le)]

theorem schurNode_mem_window {K p j N : ℕ} (hK : 2 ≤ K) (hp : p < 4) :
    let a := schurVQuarter (schurVLow K) (schurVHigh K) p
    let b := schurVQuarter (schurVLow K) (schurVHigh K) (p+1)
    (a+b)/2+((b-a)/2)*Real.cos (schurAngle N j) ∈ Icc (schurVLow K) (schurVHigh K) := by
  intro a b
  obtain ⟨hlo,hab,hhi⟩ := schurV_quarter_order (schurVLow_lt_high hK) hp
  have hL := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (schurAngle N j))
    (show 0 ≤ (b-a)/2 by linarith only [hab])
  have hU := mul_le_mul_of_nonneg_left (Real.cos_le_one (schurAngle N j))
    (show 0 ≤ (b-a)/2 by linarith only [hab])
  exact ⟨hlo.trans (by linarith only [hL]), (by linarith only [hU] : _ ≤ b).trans hhi⟩

theorem schurLegendre_square_arg_mem {K n : ℕ} (hn : 2 ≤ n) (hnK : n ≤ K)
    {v : ℝ} (hv : v ∈ Icc (schurVLow K) (schurVHigh K)) :
    0 ≤ (Real.log (n:ℝ))^2*v ∧ (Real.log (n:ℝ))^2*v ≤ 1 := by
  have hK : 2 ≤ K := hn.trans hnK
  have hK' : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hL : 0 < Real.log (K:ℝ) := Real.log_pos hK'
  have hv₀ := (schurVLow_pos hK).le.trans hv.1
  refine ⟨mul_nonneg (sq_nonneg _) hv₀,?_⟩
  have H := Real.log_le_log (show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n))
    (show (n:ℝ) ≤ K by exact_mod_cast hnK)
  have H₀ : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  calc
    _ ≤ (Real.log (K:ℝ))^2*schurVHigh K :=
      mul_le_mul (pow_le_pow_left₀ H₀ H 2) hv.2 hv₀ (sq_nonneg _)
    _ = 1 := by
      unfold schurVHigh
      field_simp [hL.ne']

#print axioms schurNode_mem_window
#print axioms schurLegendre_square_arg_mem

end Nuttall
