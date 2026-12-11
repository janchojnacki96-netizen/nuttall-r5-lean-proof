import Nuttall.DeficitIPhysicalLowerRegularExitP
import Nuttall.DeficitIPhysicalExteriorYUSReflection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Nuttall.DeficitI

open Complex Set TruncatedDeformation HomogeneousRow CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog Airy Airy.Saddle
open scoped ComplexConjugate Matrix
noncomputable section

private theorem d7_entryConj_inverse_of_det (A : Mat) (h : A.det ≠ 0) :
    (d7Reflection false A)⁻¹ = d7Reflection false (A⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← d7Reflection_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    d7Reflection_one]

/-- Quotient in the local regular-exit frame. The lower P is the
manuscript's reflected shifted P, not a fresh arbitrary lower
matrix. The physical exterior row uses the same ℓ, so the common
scalar parity remains in H. This quotient identity is off seam and
does not itself assert a neighborhood continuation. -/
theorem physicalLowerRegularExteriorH_height_reflection {n q : ℕ}
    {a b u h R lam eps τ d : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im)
    (hχ : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hχd : ∀ t ∈ Ioo (-b) b, DifferentiableAt ℝ χ t)
    (hd : 0 < d) (hW : 128 ≤ d*w.re)
    (p : ℤ) (hq : (q:ℝ)*lam = (p:ℝ)) (c : Fin n → ℂ)
    (P : ℂ → Mat) (hdet : (P w).det ≠ 0) :
    let G := fun z => localG u h R lam eps z (rootSheet a u z (curvedRoot a b χ z))
    let Φ := fun z => phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)
    let f := fun z => Complex.exp (weightLog d z)
    let ell := upperVerticalGConstant a u h R lam eps
    let coeff := fun z => d7ExitCoefficient (f z) (Φ z) (q:ℝ)
    let YU := physicalHomogeneousY c a b χ q τ d
    let YL := physicalHomogeneousY (fun j => conj (c j)) a b χ q τ d
    let l := conj w
    let Urow := Matrix.replicateRow (Fin 1)
      (physicalYUSRow none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1))
    let Lrow := Matrix.replicateRow (Fin 1)
      (physicalYUSRow none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1))
    let UP := d7ShiftExit (decide (w.re<a)) (P w) (coeff w)
    let LP := physicalLowerRegularExitP a P coeff l
    Lrow*LP⁻¹ = ((-1:ℂ)^p) • ((Urow*UP⁻¹).map conj) := by
  intro G Φ f ell coeff YU YL l Urow Lrow UP LP
  have hUP : UP.det ≠ 0 := by
    dsimp only [UP,d7ShiftExit]
    split_ifs
    · rw [Matrix.det_mul]
      have hd7 : (d7ExitShear (coeff w)).det = 1 := by
        simp [d7ExitShear, Matrix.det_fin_two]
      rw [hd7,mul_one]
      exact hdet
    · exact hdet
  have hLP : LP = d7Reflection false UP :=
    physicalLowerRegularExitP_height_reflection hu hb hw hd hW P
  have hLrow : Lrow = ((-1:ℂ)^p) • Urow.map conj := by
    apply Matrix.ext
    intro i j
    change physicalYUSRow none q ell (G l) (f l) (Φ l) (YL l 0) (YL l 1) j =
      (-1:ℂ)^p * conj (physicalYUSRow none q ell (G w) (f w) (Φ w) (YU w 0) (YU w 1) j)
    exact physicalExteriorYUS_height_reflection hu hb hw hχ hχd p hq c j
  rw [hLP, d7_entryConj_inverse_of_det UP hUP, hLrow, Matrix.map_mul (f := conj)]
  have H : d7Reflection false UP⁻¹ = (UP⁻¹).map conj := by
    simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
  rw [H]
  change (((-1:ℂ)^p) • Urow.map conj) * (UP⁻¹).map conj =
    ((-1:ℂ)^p) • (Urow.map conj * (UP⁻¹).map conj)
  exact Matrix.smul_mul ((-1:ℂ)^p) (Urow.map conj) ((UP⁻¹).map conj)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalLowerRegularExteriorH_height_reflection
