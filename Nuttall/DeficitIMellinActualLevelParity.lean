import Nuttall.DeficitIPhysicalUpperVerticalGSum
import Nuttall.DeficitIMellinActualExteriorWeightPhase
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIMellinActualExteriorRayJump

/-! The two already used phase levels differ by one full logarithmic
period, but the row uses the *half* level. On the literal degree
q*lam=p their rows differ by (-1)^p, whereas the vertical jump is
unchanged. All polynomial, density, point and model data are fixed. -/

noncomputable section
open Complex
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Matrix

namespace Nuttall.DeficitI
set_option autoImplicit false

theorem upperVerticalGConstant_sub_calibratedMellinLevel
    {a u h R lam ε : ℝ} (hu : 0 < u) (hh : 0 < h) :
    upperVerticalGConstant a u h R lam ε - calibratedMellinLevel a u h R lam ε =
      2*(lam:ℂ)*(Real.pi:ℂ)*I := by
  unfold upperVerticalGConstant calibratedMellinLevel orientedMellinLevel
  rw [Real.log_mul hh.ne' hu.ne']
  push_cast <;> ring

private theorem mellinParity_mul_self (p : ℕ) :
    (-1:ℂ)^p * (-1:ℂ)^p = 1 := by
  rw [← mul_pow] <;> simp

private theorem mellinParity_mul_mul (p : ℕ) (x y : ℂ) :
    (x*((-1:ℂ)^p*y))*(((-1:ℂ)^p)*y) = x*y*y := by
  calc
    _ = ((-1:ℂ)^p * (-1:ℂ)^p)*(x*y*y) := by ring
    _ = _ := by rw [mellinParity_mul_self,one_mul]

theorem physicalMellinOuterExponential_upper_level
    {q p : ℕ} {a b u h R lam ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ)) (w : ℂ) :
    physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
      (upperVerticalGConstant a u h R lam ε) w =
    (-1:ℂ)^p * physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
      (calibratedMellinLevel a u h R lam ε) w := by
  let c := (Real.pi:ℂ)*I
  have hQ : (q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hp
  have hLevel := upperVerticalGConstant_sub_calibratedMellinLevel
    (a:=a) (R:=R) (lam:=lam) (ε:=ε) hu hh
  have hPhase (G : ℂ) :
      (q:ℂ)*(G-upperVerticalGConstant a u h R lam ε/2) =
        (p:ℂ)*(-c)+(q:ℂ)*(G-calibratedMellinLevel a u h R lam ε/2) := by
    dsimp only [c]
    linear_combination -(q:ℂ)/2*hLevel-(Real.pi:ℂ)*I*hQ
  have hExp : Complex.exp ((p:ℂ)*(-c))=(-1:ℂ)^p := by
    rw [Complex.exp_nat_mul]
    have hBase : Complex.exp (-c)=(-1:ℂ) := by
      dsimp only [c]
      rw [Complex.exp_neg,Complex.exp_pi_mul_I] <;> norm_num
    rw [hBase]
  simp only [physicalMellinOuterExponential,Complex.ofReal_natCast]
  rw [hPhase,Complex.exp_add,hExp]

private theorem physicalMellinGaugeDivide_upper_level
    {q p : ℕ} {a b u h R lam ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ)) (w P : ℂ) :
    P / physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
      (upperVerticalGConstant a u h R lam ε) w =
    (-1:ℂ)^p * (P / physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
      (calibratedMellinLevel a u h R lam ε) w) := by
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ
    (calibratedMellinLevel a u h R lam ε) w
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hs : (-1:ℂ)^p ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [physicalMellinOuterExponential_upper_level hu hh hp]
  change P/((-1:ℂ)^p*E)=(-1:ℂ)^p*(P/E)
  apply (div_eq_iff (mul_ne_zero hs hE)).2
  symm
  calc
    _ = ((-1:ℂ)^p * (-1:ℂ)^p)*(P/E*E) := by ring
    _ = _ := by rw [mellinParity_mul_self,div_mul_cancel₀ _ hE,one_mul]

/-- Both entries carry the *same* parity scalar, including the entry
divided by the gauge. This is not row equality at odd degree. -/
theorem physicalMellinNormalizedRow_upper_level
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (w : ℂ) :
    physicalMellinNormalizedRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) w =
    let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c
      (calibratedMellinLevel a u h R lam ε) w
    (((-1:ℂ)^p)*U.1,((-1:ℂ)^p)*U.2) := by
  apply Prod.ext
  · exact physicalMellinGaugeDivide_upper_level hu hh hp w _
  · dsimp only [physicalMellinNormalizedRow]
    rw [physicalMellinOuterExponential_upper_level hu hh hp]
    ring

/-- The two fixed-level actual bank rows obtained from the same
Y₂ value (including each limit of the common normal sequence). -/
theorem physicalMellinExteriorRowWithY₂_upper_level
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (w Y₂ : ℂ) :
    physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) w Y₂ =
    let H := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c
      (calibratedMellinLevel a u h R lam ε) w Y₂
    (((-1:ℂ)^p)*H.1,((-1:ℂ)^p)*H.2) := by
  apply Prod.ext <;>
    dsimp only [physicalMellinExteriorRowWithY₂] <;>
    rw [physicalMellinGaugeDivide_upper_level hu hh hp,
      physicalMellinOuterExponential_upper_level hu hh hp] <;> ring

theorem physicalMellinExteriorRow_upper_level
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (w : ℂ) :
    physicalMellinExteriorRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) w =
    let H := physicalMellinExteriorRow q p a b u h R lam d ε χ c
      (calibratedMellinLevel a u h R lam ε) w
    (((-1:ℂ)^p)*H.1,((-1:ℂ)^p)*H.2) := by
  simpa only [physicalMellinExteriorRowWithY₂_eq_literal] using
    (physicalMellinExteriorRowWithY₂_upper_level
      (q:=q) (p:=p) (a:=a) (b:=b) (u:=u) (h:=h) (R:=R)
      (lam:=lam) (d:=d) (ε:=ε) (χ:=χ) hu hh hp c w
      (physicalMellinY₂ q p a b d ε χ c w))

theorem physicalMellinLensRow_upper_level
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (r : Option Bool) (w : ℂ) (i : Fin 2) :
    physicalMellinLensRow r q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) w i =
    ((-1:ℂ)^p)*physicalMellinLensRow r q p a b u h R lam d ε χ c
      (calibratedMellinLevel a u h R lam ε) w i := by
  let U₁ := physicalMellinNormalizedRow q p a b u h R lam d ε χ c
    (upperVerticalGConstant a u h R lam ε) w
  let U₂ := physicalMellinNormalizedRow q p a b u h R lam d ε χ c
    (calibratedMellinLevel a u h R lam ε) w
  let S := physicalSLensCoefficient r q (Complex.exp (weightLog d w))
    (phaseWithRoot a u h R lam ε w (curvedRoot a b χ w))
  have hU : U₁ = (((-1:ℂ)^p)*U₂.1,((-1:ℂ)^p)*U₂.2) :=
    physicalMellinNormalizedRow_upper_level hu hh hp c w
  have hU₁ : U₁.1 = ((-1:ℂ)^p)*U₂.1 := congrArg Prod.fst hU
  have hU₂ : U₁.2 = ((-1:ℂ)^p)*U₂.2 := congrArg Prod.snd hU
  fin_cases i
  · change U₁.1+U₁.2*S = ((-1:ℂ)^p)*(U₂.1+U₂.2*S)
    rw [hU₁,hU₂]
    ring
  · change U₁.2 = ((-1:ℂ)^p)*U₂.2
    exact hU₂

/-- For either literal fixed model on the right, the H row uses
the same scalar. In particular this applies with the actual N⁻¹;
it does not identify two separately chosen model matrices. -/
theorem physicalMellinLensModelRow_upper_level
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (r : Option Bool) (w : ℂ)
    (Ninv : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    ((physicalMellinLensRow r q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) w) ᵥ* Ninv) i =
    ((-1:ℂ)^p)*((physicalMellinLensRow r q p a b u h R lam d ε χ c
      (calibratedMellinLevel a u h R lam ε) w) ᵥ* Ninv) i := by
  simp only [Matrix.vecMul,dotProduct,Finset.mul_sum,
    physicalMellinLensRow_upper_level hu hh hp,mul_assoc]

/-- The conjugated vertical jump (and hence its mismatch from I)
is identical, because its coefficient contains the square. -/
theorem physicalMellinExteriorRayJump_upper_level_eq_calibrated
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hp : (q:ℝ)*lam = (p:ℝ)) (w : ℂ) :
    physicalMellinExteriorRayJump q a b u h R lam d ε χ
      (upperVerticalGConstant a u h R lam ε) w =
    physicalMellinExteriorRayJump q a b u h R lam d ε χ
      (calibratedMellinLevel a u h R lam ε) w := by
  simp only [physicalMellinExteriorRayJump,
    physicalMellinOuterExponential_upper_level hu hh hp,mellinParity_mul_mul]

end Nuttall.DeficitI
