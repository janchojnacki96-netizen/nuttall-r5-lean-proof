import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Nuttall

/-- A signed fixed-point division rounds towards minus infinity. -/
theorem signedDivision_error {z d : ℤ} (hd : 0 < d) :
    0 ≤ (z:ℝ)/(d:ℝ)-((z/d:ℤ):ℝ) ∧
      (z:ℝ)/(d:ℝ)-((z/d:ℤ):ℝ) ≤ 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hz : ((z%d:ℤ):ℝ)+(d:ℝ)*((z/d:ℤ):ℝ) = (z:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv z d
  have h₀ : 0 ≤ ((z%d:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg z hd.ne'
  have h₁ : ((z%d:ℤ):ℝ) ≤ (d:ℝ) := by exact_mod_cast (Int.emod_lt_of_pos z hd).le
  have heq : (z:ℝ)/(d:ℝ)-((z/d:ℤ):ℝ) = ((z%d:ℤ):ℝ)/(d:ℝ) := by
    apply (eq_div_iff hd'.ne').2
    field_simp [hd'.ne']
    linarith only [hz]
  rw [heq]
  exact ⟨div_nonneg h₀ hd'.le,(div_le_one hd').2 h₁⟩

def legendreFixedProduct (Q x y : ℤ) : ℤ := x*y/Q

theorem legendreFixedProduct_error {Q x y : ℤ} (hQ : 0 < Q) :
    0 ≤ ((x:ℝ)/Q)*((y:ℝ)/Q) - (legendreFixedProduct Q x y:ℝ)/Q ∧
      ((x:ℝ)/Q)*((y:ℝ)/Q) - (legendreFixedProduct Q x y:ℝ)/Q ≤ 1/(Q:ℝ) := by
  have H := signedDivision_error (z:=x*y) hQ
  have hQ' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hE : ((x:ℝ)/Q)*((y:ℝ)/Q) - (legendreFixedProduct Q x y:ℝ)/Q =
      ((((x*y:ℤ):ℝ)/(Q:ℝ)) - ((x*y/Q:ℤ):ℝ))/(Q:ℝ) := by
    unfold legendreFixedProduct
    push_cast
    ring
  rw [hE]
  exact ⟨div_nonneg H.1 hQ'.le,div_le_div_of_nonneg_right H.2 hQ'.le⟩

/-- The same two outward divisions used in the archived fixed-point
Legendre replay. The index j computes degree j+2 from j and j+1. -/
def legendreFixedNext (Q x v w : ℤ) (j : ℕ) : ℤ :=
  ((2*(j:ℤ)+3)*legendreFixedProduct Q x w-((j:ℤ)+1)*v)/((j:ℤ)+2)

theorem legendreFixedNext_error {Q x v w : ℤ} (hQ : 0 < Q) (j : ℕ) :
    |(legendreFixedNext Q x v w j:ℝ)/(Q:ℝ) -
        (((x:ℝ)/Q)*((w:ℝ)/Q) +
          ((j:ℝ)+1)/((j:ℝ)+2)*(((x:ℝ)/Q)*((w:ℝ)/Q)-(v:ℝ)/Q))| ≤ 3/(Q:ℝ) := by
  let D : ℝ := Q
  let P := (legendreFixedProduct Q x w:ℝ)/D
  let X := ((x:ℝ)/D)*((w:ℝ)/D)
  let a := (j:ℝ)+2
  let W := (v:ℝ)/D
  let y := (legendreFixedNext Q x v w j:ℝ)/D
  let c := (2*(j:ℝ)+3)/a
  let b := ((j:ℝ)+1)/a
  have hD : 0 < D := by
    change (0:ℝ) < (Q:ℝ)
    exact_mod_cast hQ
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c ∧ c ≤ 2 := by
    refine ⟨by dsimp [c]; positivity,(div_le_iff₀ ha).2 ?_⟩
    dsimp [a]
    linarith
  have hprod : 0 ≤ X-P ∧ X-P ≤ 1/D := legendreFixedProduct_error hQ
  have hb : 0 < (j:ℤ)+2 := by positivity
  have H := signedDivision_error
    (z:=(2*(j:ℤ)+3)*legendreFixedProduct Q x w-((j:ℤ)+1)*v) hb
  push_cast at H
  have hy : 0 ≤ c*P-b*W-y ∧ c*P-b*W-y ≤ 1/D := by
    have hEq : c*P-b*W-y =
        (((2*(j:ℝ)+3)*(legendreFixedProduct Q x w:ℝ)-((j:ℝ)+1)*(v:ℝ))/a
          -(legendreFixedNext Q x v w j:ℝ))/D := by
      dsimp only [c,P,b,W,y]
      ring
    rw [hEq]
    exact ⟨div_nonneg H.1 hD.le,div_le_div_of_nonneg_right H.2 hD.le⟩
  have hE : c*X-b*W - y = c*(X-P)+(c*P-b*W-y) := by ring
  have hEq : c*X-b*W = X+b*(X-W) := by
    dsimp only [c,b,a]
    field_simp
    ring
  change |y-(X+b*(X-W))| ≤ 3/D
  rw [← hEq,abs_sub_comm,hE]
  have h₀ : 0 ≤ c*(X-P)+(c*P-b*W-y) := add_nonneg (mul_nonneg hc.1 hprod.1) hy.1
  have h₁ := add_le_add (mul_le_mul hc.2 hprod.2 hprod.1 (by norm_num)) hy.2
  rw [abs_of_nonneg h₀]
  exact h₁.trans_eq (by ring)

/-- At step j, record the scaled values of degrees j and j+1. -/
def legendreFixedWalk (Q x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (Q,x)
  | j+1 =>
    let v := legendreFixedWalk Q x j
    (v.2,legendreFixedNext Q x v.1 v.2 j)

def legendreFixedValue (Q x : ℤ) (j : ℕ) : ℤ := (legendreFixedWalk Q x j).1

theorem legendreFixedValue_step (Q x : ℤ) (j : ℕ) :
    legendreFixedValue Q x (j+2) =
      legendreFixedNext Q x (legendreFixedValue Q x j) (legendreFixedValue Q x (j+1)) j := rfl

#print axioms legendreFixedProduct_error
#print axioms legendreFixedNext_error
#print axioms legendreFixedValue_step

end Nuttall
