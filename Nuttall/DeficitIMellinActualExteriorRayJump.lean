import Nuttall.DeficitIMellinActualExteriorD8RayTrace

/-! The exact exterior jump for the upwards vertical source.
There is one physical exponential gauge and one actual outer
matrix on both banks. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.OuterModel Nuttall.DeficitI.JumpAlgebra
open scoped Matrix

noncomputable section

set_option autoImplicit false

/-- The actual forward outer factor corresponding to the already
defined physicalMellinOuterModelInv. -/
def physicalMellinOuterModel (a b d : ℝ) (χ : ℝ→ℝ) (w : ℂ) : Mat2 :=
  outerModel (szegoInfinity a b χ (deriv χ) (weightLog d)) (curvedGamma a b χ w)
    (szegoFunction a b χ (deriv χ) (weightLog d) w)

/-- The vertical exterior jump is conjugation of the exact upper
shear by the actual outer matrix. The shear multiplier is the
literal Mellin weight times the square of the one common gauge. -/
def physicalMellinExteriorRayJump (q : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (ell w : ℂ) : Mat2 :=
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  physicalMellinOuterModel a b d χ w *
    upper (physicalMellinExpWeight q d ε w*E*E) *
    physicalMellinOuterModelInv a b d χ w

/-- Read the already literal pair as a matrix row, without changing
either coordinate or its normalization. -/
def physicalMellinExteriorVecWithY₂ (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (c : Fin p → ℂ) (ell w Y : ℂ) : Row2 :=
  let r := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell w Y
  ![r.1,r.2]

private theorem physicalMellinExteriorVecWithY₂_eq_gauges
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (c : Fin p → ℂ) (ell w Y : ℂ) :
    let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
    physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell w Y =
      (![ (kernelPolynomial c).eval w,Y] ᵥ* gauge E) ᵥ* physicalMellinOuterModelInv a b d χ w := by
  intro E
  let N := physicalMellinOuterModelInv a b d χ w
  let P := (kernelPolynomial c).eval w
  have he : (![P,Y] ᵥ* gauge E : Row2) = ![P/E,Y*E] := by
    funext i
    fin_cases i <;> simp [JumpAlgebra.gauge,Matrix.vecMul,dotProduct,Fin.sum_univ_two,div_eq_mul_inv]
  change physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell w Y =
    (![P,Y] ᵥ* gauge E) ᵥ* N
  rw [he]
  funext i
  fin_cases i <;>
    simp [physicalMellinExteriorVecWithY₂,physicalMellinExteriorRowWithY₂,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two,P,E,N,mul_assoc]

/-- The raw scalar west−east jump transports exactly to the
normalized exterior row, with no arbitrary projection. -/
theorem physicalMellinExteriorVecWithY₂_ray_jump
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (c : Fin p → ℂ) (ell w Yp Ym : ℂ)
    (hY : Yp-Ym=(kernelPolynomial c).eval w*physicalMellinExpWeight q d ε w) :
    physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell w Yp =
      physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell w Ym ᵥ*
        physicalMellinExteriorRayJump q a b u h R lam d ε χ ell w := by
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  let N := physicalMellinOuterModel a b d χ w
  let Ninv := physicalMellinOuterModelInv a b d χ w
  let P := (kernelPolynomial c).eval w
  let F := physicalMellinExpWeight q d ε w
  have hE : E≠0 := Complex.exp_ne_zero _
  have raw : (![P,Yp] : Row2)= ![P,Ym] ᵥ* upper F := by
    funext i
    fin_cases i
    · simp [upper,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    · simp [upper,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      change Yp=P*F+Ym
      exact sub_eq_iff_eq_add.mp hY
  have normalized := row_transport_jump (A:=gauge E) (Ai:=gaugeInv E) (B:=gauge E)
    raw (gauge_inverse E hE).1
  rw [normalize_ray E F hE] at normalized
  have hN : Ninv*N=1 :=
    (outerModel_inverse _ _ _ (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero a b χ w) (Complex.exp_ne_zero _)).2
  have outer := row_transport_jump (A:=Ninv) (Ai:=N) (B:=Ninv) normalized hN
  rw [physicalMellinExteriorVecWithY₂_eq_gauges q p a b u h R lam d ε χ c ell w Yp,
    physicalMellinExteriorVecWithY₂_eq_gauges q p a b u h R lam d ε χ c ell w Ym]
  exact outer

end

#print axioms Nuttall.DeficitI.physicalMellinExteriorVecWithY₂_ray_jump

end Nuttall.DeficitI
