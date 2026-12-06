import Nuttall.SchurNodeArguments
import Nuttall.LegendreFixedReplay

namespace Nuttall

open W5 Polynomial
open scoped Polynomial

def schurNodeFixedArg (Q : ℕ) (I : QInterval) : ℤ := ⌊(Q:ℚ)*(I.lo+I.hi)/2⌋

def schurNodeFixedArgError (Q : ℕ) (I : QInterval) : ℚ :=
  let x := schurNodeFixedArg Q I
  max (((x:ℚ)/Q)-I.lo) (I.hi-((x:ℚ)/Q))

theorem schurNodeFixedArg_error {Q : ℕ} (I : QInterval) {x : ℝ} (hx : I.ContainsReal x) :
    |(schurNodeFixedArg Q I:ℝ)/Q-x| ≤ (schurNodeFixedArgError Q I:ℝ) := by
  rw [abs_le]
  simp only [schurNodeFixedArgError,Rat.cast_max,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  constructor
  · have H := le_max_right ((schurNodeFixedArg Q I:ℝ)/Q-(I.lo:ℝ)) ((I.hi:ℝ)-(schurNodeFixedArg Q I:ℝ)/Q)
    linarith only [H,hx.2]
  · have H := le_max_left ((schurNodeFixedArg Q I:ℝ)/Q-(I.lo:ℝ)) ((I.hi:ℝ)-(schurNodeFixedArg Q I:ℝ)/Q)
    linarith only [H,hx.1]

def schurNodeLegendreError (Q l : ℕ) (I : QInterval) : ℚ :=
  let e := schurNodeFixedArgError Q I
  (l:ℚ)*e+(l:ℚ)*((l:ℚ)-1)/2*(3/(Q:ℚ)+4*e)

def schurNodeLegendreBox (Q l : ℕ) (I : QInterval) : QInterval :=
  let P := (legendreFixedValue (Q:ℤ) (schurNodeFixedArg Q I) l:ℚ)/Q
  let e := schurNodeLegendreError Q l I
  ⟨P-e,P+e⟩

theorem schurNodeLegendreBox_contains {Q l : ℕ} (hQ : 0 < Q) (I : QInterval) {z : ℝ}
    (hz : 0 ≤ z ∧ z ≤ 1) (hx : I.ContainsReal (1-2*z))
    (hcheck : (legendreFixedWalkChecked (Q:ℤ) (schurNodeFixedArg Q I) l).2 = true) :
    (schurNodeLegendreBox Q l I).ContainsReal (aeval z (shiftedLegendre l)) := by
  have H := schurNodeFixedArg_error (Q:=Q) I hx
  have he := (abs_nonneg _).trans H
  have hZ : |1-2*z| ≤ 1 := abs_le.mpr ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  have h := legendreFixedValue_approx (show (0:ℤ) < (Q:ℤ) by exact_mod_cast hQ) hZ he
    (by simpa only [Int.cast_natCast] using H) l hcheck
  have h' := abs_le.mp h
  simp only [schurNodeLegendreBox,QInterval.ContainsReal,schurNodeLegendreError,
    Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_mul,
    Rat.cast_one,Rat.cast_ofNat]
  simp only [Int.cast_natCast] at h'
  constructor <;> linarith only [h'.1,h'.2]

#print axioms schurNodeLegendreBox_contains

end Nuttall
