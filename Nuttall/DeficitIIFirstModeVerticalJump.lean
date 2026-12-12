import Nuttall.DeficitIIFirstModeVerticalSzego
import Nuttall.DeficitIIVerticalPhaseDecay
import Nuttall.DeficitICurvedRootExteriorPhaseRay
import Nuttall.DeficitID9QuantitativeGate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.PhysicalVerticalJumpBound
open scoped Matrix Matrix.Norms.Operator ENNReal

noncomputable section

set_option autoImplicit false

/-- Literal first-mode prefactor on BOTH
    signed physical vertical rays. -/
theorem firstMode_prefactor_ray_bound
    {a b σ d t : ℝ}
    (hd : 144 ≤ d)
    (ha : |a| ≤ 1/2)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t) :
    ‖firstModePrefactor d
      (exteriorPhaseRayPoint a b σ t)‖ ≤
        75*(1+t)^2 := by

  let w := exteriorPhaseRayPoint a b σ t

  have hd0 : 0 < d := by linarith

  have hre : w.re = a := by
    simp [w,exteriorPhaseRayPoint,
      Complex.mul_re]

  have him : |w.im| = b+t := by
    have H : w.im = σ*(b+t) := by
      simp [w,exteriorPhaseRayPoint,
        Complex.mul_im]

    rw [H,abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ b+t)]

    rcases hσ with h | h <;> simp [h]

  have hnorm1 : 1 ≤ ‖w‖ := by
    have H := Complex.abs_im_le_norm w
    rw [him] at H
    linarith only [H,hb,ht]

  have hsector : -‖w‖/2 ≤ w.re := by
    rw [hre]
    linarith only [(abs_le.mp ha).1,hnorm1]

  have hlarge : 144 ≤ d*‖w‖ :=
    hd.trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hnorm1 hd0.le)

  have hnorm :
      ‖w‖ ≤ |a|+b+t := by
    have H := Complex.norm_le_abs_re_add_abs_im w
    rw [hre,him] at H
    linarith only [H]

  have hpoly :
      1+‖w‖ ≤ 5*(1+t) := by
    linarith only [hnorm,ha,hb3,ht]

  calc
    _ ≤ 3*(1+‖w‖)^2 :=
      firstMode_prefactor_polynomial_sector
        hd0 hsector hlarge

    _ ≤ 3*(5*(1+t))^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀
          (by positivity : 0 ≤ 1+‖w‖)
          hpoly 2)
        (by norm_num)

    _ = _ := by ring

/-- The actual vertical jump, using B14's
    curved-root phase and first-mode model.

    No full Mellin weight and no zeta factor. -/
def firstModeVerticalDelta
    (q a b u h R lam d ε σ : ℝ)
    (χ : ℝ → ℝ) (t : ℝ) : Mat2 :=
  let w := exteriorPhaseRayPoint a b σ t
  let φ := phaseWithRoot a u h R lam ε w
    (curvedRoot a b χ w)
  firstModeOuterValueB16 a b d χ w *
    verticalNilpotent
      (firstModePrefactor d w *
        Complex.exp ((q:ℂ)*φ)) *
    firstModeOuterModelInv a b d χ w

/-- Exact conjugated upper triangular jump.
    This is the matrix identity required
    by the actual homogeneous row. -/
theorem firstModeVerticalDelta_eq_jump_sub_one
    (q a b u h R lam d ε σ : ℝ)
    (χ : ℝ → ℝ) (t : ℝ) :
    let w := exteriorPhaseRayPoint a b σ t
    let φ := phaseWithRoot a u h R lam ε w
      (curvedRoot a b χ w)
    firstModeVerticalDelta
      q a b u h R lam d ε σ χ t =
        firstModeOuterValueB16 a b d χ w *
          upper
            (firstModePrefactor d w *
              Complex.exp ((q:ℂ)*φ)) *
          firstModeOuterModelInv a b d χ w-1 := by

  intro w φ

  let dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  let γ := curvedGamma a b χ w

  let D :=
    szegoFunction a b χ (deriv χ)
      (firstModeLog d) w

  have hNNi :
      firstModeOuterValueB16 a b d χ w *
        firstModeOuterModelInv a b d χ w = 1 :=
    (outerModel_inverse dinf γ D
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)).1

  change
    firstModeOuterValueB16 a b d χ w *
      verticalNilpotent
        (firstModePrefactor d w *
          Complex.exp ((q:ℂ)*φ)) *
      firstModeOuterModelInv a b d χ w = _

  rw [←upper_sub_one_verticalNilpotent,
    mul_sub,mul_one,sub_mul,hNNi]

/-- This BV is DERIVED from the actual
    Szego and quarter-root model. -/
def firstModeVerticalJumpConstant
    (r B G L : ℝ) : ℝ :=
  450*Real.exp 2*
    firstModeVerticalModelConstant r B G L

theorem firstModeVerticalJumpConstant_nonneg
    (r B G L : ℝ) :
    0 ≤ firstModeVerticalJumpConstant r B G L := by
  unfold firstModeVerticalJumpConstant
    firstModeVerticalModelConstant
  positivity

/-- Literal vertical jump: both signed rays,
    actual model bounds, signed B5 phase,
    and the integrable linear tail.

    No assumed model norm and no assumed BV. -/
theorem firstModeVerticalDelta_envelope_signed
    {q a b u h R lam d ε ρ Xr L r B G : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L r B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (he : 0 ≤ ε)
    (hemax : ε ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*ε^3)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+ε))
    (hq : 0 ≤ q)
    (hd : 144 ≤ d)
    (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)
    (hRate : 1920 ≤ q*ε)
    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : ρ ≤ t) :
    ‖firstModeVerticalDelta
      q a b u h R lam d ε σ χ t‖ ≤
        (firstModeVerticalJumpConstant
          r B G L/Real.sqrt ρ) *
          Real.exp (-(q*(ε/960)*ρ^(3/2:ℝ))) *
          Real.exp (-t) := by

  let w := exteriorPhaseRayPoint a b σ t

  let φ := phaseWithRoot a u h R lam ε w
    (curvedRoot a b χ w)

  let z :=
    firstModePrefactor d w *
      Complex.exp ((q:ℂ)*φ)

  let N := firstModeOuterValueB16 a b d χ w
  let Ni := firstModeOuterModelInv a b d χ w

  let P := firstModeVerticalModelConstant r B G L
  let k := q*ε/480
  let B₀ := (P/Real.sqrt ρ)*75

  have ht0 : 0 < t := hρ.trans_le ht

  have hb0 : 0 < b :=
    zero_lt_one.trans_le hb

  have hk : 4 ≤ k := by
    unfold k
    linarith only [hRate]

  have hP : 0 ≤ P := by
    unfold P firstModeVerticalModelConstant
    positivity

  have hB₀ : 0 ≤ B₀ := by
    unfold B₀
    positivity

  have haHalf : |a| ≤ 1/2 := by

    have H :=
      pow_le_pow_left₀ he hemax 3

    nlinarith only [H,hab]

  have hRoot :
      curvedRoot a b χ w =
        exteriorPhaseRoot a b σ w :=
    curvedRoot_eq_exteriorPhaseRoot_on_ray
      hb0 ht0 hσ

  have hφ :
      φ.re ≤ -(ε/480) *
        min (t^(3/2:ℝ)) t := by

    change
      (phaseWithRoot a u h R lam ε w
        (curvedRoot a b χ w)).re ≤ _

    rw [hRoot]

    exact
      exteriorPhysicalPhase_decay_signed
        hu hu' hh hh' hR hb hb3
        he hemax ha hab hb₂ hs hl hσ ht0.le

  have hExp :
      ‖Complex.exp ((q:ℂ)*φ)‖ ≤
        Real.exp
          (-k*min (t^(3/2:ℝ)) t) := by

    rw [Complex.norm_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]

    apply Real.exp_le_exp.mpr

    have H :=
      mul_le_mul_of_nonneg_left hφ hq

    unfold k

    nlinarith only [H]

  have hf :
      ‖firstModePrefactor d w‖ ≤
        75*(1+t)^2 :=
    firstMode_prefactor_ray_bound
      hd haHalf hb hb3 hσ ht0.le

  have hz :
      ‖z‖ ≤ 75*(1+t)^2 *
        Real.exp (-k*min (t^(3/2:ℝ)) t) := by

    unfold z
    rw [norm_mul]

    exact mul_le_mul hf hExp
      (norm_nonneg _) (by positivity)

  have hModel :
      ‖N‖*‖Ni‖ ≤ P/Real.sqrt ρ :=
    firstModeOuter_product_ray
      HS hL hb3 hρ hρ₁ hσ ht

  calc
    ‖firstModeVerticalDelta
      q a b u h R lam d ε σ χ t‖ =
        ‖N*verticalNilpotent z*Ni‖ := rfl

    _ ≤
        (‖N‖*‖verticalNilpotent z‖)*‖Ni‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right
          (Matrix.linfty_opNorm_mul _ _)
          (norm_nonneg _))

    _ = (‖N‖*‖Ni‖)*‖z‖ := by
      rw [verticalNilpotent_norm]
      ring

    _ ≤
        (P/Real.sqrt ρ) *
          (75*(1+t)^2 *
            Real.exp
              (-k*min (t^(3/2:ℝ)) t)) :=
      mul_le_mul hModel hz
        (norm_nonneg _) (by positivity)

    _ = B₀*(1+t)^2 *
          Real.exp (-k*min (t^(3/2:ℝ)) t) := by
      unfold B₀
      ring

    _ ≤ verticalDampingEnvelope k ρ B₀ *
          Real.exp (-t) :=
      vertical_polynomial_damping_le
        hk hρ.le hρ₁ ht hB₀

    _ = _ := by

      unfold verticalDampingEnvelope
        firstModeVerticalJumpConstant B₀ P k

      rw [show
        -(q*ε/480)*ρ^(3/2:ℝ)/2 =
          -(q*(ε/960)*ρ^(3/2:ℝ)) by ring]

      ring

end
end Nuttall.DeficitII
