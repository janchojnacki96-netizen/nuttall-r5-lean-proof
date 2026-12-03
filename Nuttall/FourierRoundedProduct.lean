import Nuttall.FourierButterflyError
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- An integer pair stores a complex number on a common positive grid. -/
structure FourierGridPair where
  re : ℤ
  im : ℤ

noncomputable def FourierGridPair.decode (d : ℤ) (a : FourierGridPair) : ℂ :=
  ⟨(a.re:ℝ)/(d:ℝ), (a.im:ℝ)/(d:ℝ)⟩

/-- With d = 2^p, this is the integer product followed by the two floor
shifts in the supplement's fixed-point FFT. The errors below also hold
for a negative component of the product. -/
def FourierGridPair.roundedProduct (d : ℤ) (a b : FourierGridPair) : FourierGridPair :=
  ⟨(a.re*b.re-a.im*b.im)/d, (a.re*b.im+a.im*b.re)/d⟩

private theorem abs_grid_division_error (n d : ℤ) (hd : 0 < d) :
    |((n/d:ℤ):ℝ)/(d:ℝ) - (n:ℝ)/(d:ℝ)^2| ≤ 1/(d:ℝ) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₀ : 0 ≤ ((n%d:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg n hd.ne'
  have h₁ : ((n%d:ℤ):ℝ) < (d:ℝ) := by exact_mod_cast Int.emod_lt_of_pos n hd
  have h₂ : ((n/d:ℤ):ℝ)*(d:ℝ)+((n%d:ℤ):ℝ) = (n:ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod n d
  have he : ((n/d:ℤ):ℝ)/(d:ℝ) - (n:ℝ)/(d:ℝ)^2 =
      -((n%d:ℤ):ℝ)/(d:ℝ)^2 := by
    field_simp [hdR.ne']
    linarith only [h₂]
  rw [he,abs_div,abs_neg,abs_of_nonneg h₀,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (d:ℝ)/(d:ℝ)^2 := div_le_div_of_nonneg_right h₁.le (sq_nonneg _)
    _ = _ := by field_simp [hdR.ne']

/-- Complex norm error of the exact signed-integer floor operation. -/
theorem norm_roundedProduct_error {d : ℤ} (hd : 0 < d) (a b : FourierGridPair) :
    ‖(a.roundedProduct d b).decode d - a.decode d*b.decode d‖ ≤ 2/(d:ℝ) := by
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let z := (a.roundedProduct d b).decode d - a.decode d*b.decode d
  have hre : |z.re| ≤ 1/(d:ℝ) := by
    change |(((a.re*b.re-a.im*b.im)/d:ℤ):ℝ)/(d:ℝ) -
        ((a.re:ℝ)/(d:ℝ)*((b.re:ℝ)/(d:ℝ))-
         (a.im:ℝ)/(d:ℝ)*((b.im:ℝ)/(d:ℝ)))| ≤ _
    convert abs_grid_division_error (a.re*b.re-a.im*b.im) d hd using 2
    push_cast
    field_simp [hdR]
  have him : |z.im| ≤ 1/(d:ℝ) := by
    change |(((a.re*b.im+a.im*b.re)/d:ℤ):ℝ)/(d:ℝ) -
        ((a.re:ℝ)/(d:ℝ)*((b.im:ℝ)/(d:ℝ))+
         (a.im:ℝ)/(d:ℝ)*((b.re:ℝ)/(d:ℝ)))| ≤ _
    convert abs_grid_division_error (a.re*b.im+a.im*b.re) d hd using 2
    push_cast
    field_simp [hdR]
    <;> ring
  calc
    ‖z‖ ≤ |z.re|+|z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1/(d:ℝ)+1/(d:ℝ) := add_le_add hre him
    _ = _ := by ring

/-- A rounded product in the plus butterfly. Integer addition is exact
after decoding; only the product contributes a new rounding error. -/
theorem norm_roundedButterfly_add_error {d : ℤ} (hd : 0 < d)
    {x y w : ℂ} {E η M : ℝ} (a b v : FourierGridPair)
    (hx : ‖a.decode d-x‖ ≤ E) (hy : ‖b.decode d-y‖ ≤ E) (hM : ‖y‖ ≤ M)
    (hw : ‖w‖ ≤ 1) (hη : ‖v.decode d-w‖ ≤ η) :
    ‖(a.decode d+(v.roundedProduct d b).decode d)-(x+w*y)‖ ≤
      (2+η)*E+η*M+2/(d:ℝ) := by
  apply fourierButterfly_add_error hx hy hM hw hη
  rw [add_sub_add_left_eq_sub]
  exact norm_roundedProduct_error hd v b

/-- The matching minus butterfly has the same product allowance. -/
theorem norm_roundedButterfly_sub_error {d : ℤ} (hd : 0 < d)
    {x y w : ℂ} {E η M : ℝ} (a b v : FourierGridPair)
    (hx : ‖a.decode d-x‖ ≤ E) (hy : ‖b.decode d-y‖ ≤ E) (hM : ‖y‖ ≤ M)
    (hw : ‖w‖ ≤ 1) (hη : ‖v.decode d-w‖ ≤ η) :
    ‖(a.decode d-(v.roundedProduct d b).decode d)-(x-w*y)‖ ≤
      (2+η)*E+η*M+2/(d:ℝ) := by
  apply fourierButterfly_sub_error hx hy hM hw hη
  rw [show (a.decode d-(v.roundedProduct d b).decode d)-
      (a.decode d-v.decode d*b.decode d) =
      -((v.roundedProduct d b).decode d-v.decode d*b.decode d) by ring,norm_neg]
  exact norm_roundedProduct_error hd v b

#print axioms norm_roundedProduct_error
#print axioms norm_roundedButterfly_add_error
#print axioms norm_roundedButterfly_sub_error

end Nuttall
