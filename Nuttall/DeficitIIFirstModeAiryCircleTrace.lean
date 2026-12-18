import Nuttall.DeficitIIFirstModeAiryCircleGeometry
import Nuttall.DeficitIIFirstModeAiryCircleValues
import Nuttall.DeficitIID9ExplicitBudget
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- Literal matching matrix on the very same
    stopped contour as B14D.

    tip=true means upper, as in D10. -/
def firstModeStoppedCircleMatching
    (stop : D10ActualStoppedContour)
    (q : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (tip : Bool)
    (w : ℂ) : Mat :=

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let PU := firstModeUpperCircleValue
    (q:ℝ) (ε^8) a b d χ (stop.F true) φ

  let P :=
    if tip then PU w else
      lowerParametrixReflection PU w

  P*firstModeOuterModelInv a b d χ w

def firstModeStoppedCircleJump
    (stop : D10ActualStoppedContour)
    (q : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ)
    (tip reverse : Bool) (w : ℂ) : Mat :=

  let J := firstModeStoppedCircleMatching
    stop q a b u h R lam d ε χ tip w

  if reverse then J⁻¹ else J

/-- The actual Part II radius is not one
    of the old manuscript logarithmic radii.

    Reuse B11's quadratic exponential
    absorption and construct D7CircleBudget. -/
theorem firstMode_d7_budget_eps8
    {q ε κ c K W M : ℝ}
    (hq : 0 < q)
    (he : 0 < ε)
    (hκ : 0 ≤ κ)
    (hc : 0 < c)
    (hK : 0 ≤ K)
    (hW : 0 ≤ W)
    (hM : 0 ≤ M)
    (hsize : 2 ≤ q*κ^2*ε^14)
    (hsmall :
      2*d7CircleConstant c K W M ≤
        q*ε^16) :
    D7CircleBudget q (ε^8) κ ε c K W M := by

  have hρ : 0 < ε^8 := pow_pos he 8

  have hρpow :
      (ε^8)^(3/2:ℝ) = ε^12 := by

    calc
      _ = ε^((8:ℝ)*(3/2:ℝ)) :=
        (Real.rpow_natCast_mul
          he.le 8 (3/2:ℝ)).symm

      _ = ε^(12:ℝ) := by norm_num

      _ = _ := Real.rpow_natCast ε 12

  have hSize :
      2 ≤ q*(κ*ε)^2*(ε^8)^(3/2:ℝ) := by

    calc
      _ ≤ q*κ^2*ε^14 := hsize

      _ = _ := by
        rw [hρpow]
        ring

  refine ⟨hq,hρ,hc,hK,hW,hM,?_,?_⟩

  · simpa only [mul_assoc] using
      d9_absorb_of_quadratic_size
        hq hρ (mul_nonneg hκ he.le)
        hSize

  · apply (div_le_iff₀
      (show 0 < q*(ε^8)^2 by positivity)).2

    rw [show (ε^8)^2 = ε^16 by ring]

    linarith only [hsmall]

/-- Pair the upper and lower actual circle
    evaluations, on one stopped geometry.

    hGeom is supplied by B17A, not by an
    assumed matching or small-norm estimate. -/
theorem firstMode_paired_circle_trace_stopped
    (stop : D10ActualStoppedContour)
    {q : ℕ} (hq : 0 < q)
    {a b u h R lam d ε Xr L η B G r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hd : 0 < d)
    (he : 0 < ε)
    (hL : 0 ≤ L)
    (hb3 : b ≤ 3)
    (hρb : ε^8 ≤ b)
    (hρr : ε^8 < r)
    (hEven : ∀ y ∈ Icc (-b) b,
      χ (-y) = χ y)
    (hRadius : ∀ tip : Bool,
      (stop.E tip).ρ = ε^8)
    (hTip : ∀ tip : Bool,
      (stop.E tip).chart.tip =
        cartPoint a (if tip then b else -b))
    (hw : ‖w-(stop.E true).chart.tip‖ =
      (stop.E true).ρ)
    (hoff : w ∉ curvedCut b χ)
    (hGeom :
      stop.F true w ∈ Complex.slitPlane ∧
      stop.Q.V⁻¹*ε^8 ≤ ‖stop.F true w‖ ∧
      (physicalSameRadiusExitWedge
        (stop.F true) (cartPoint a b)
        Complex.I 1 (2*ε^8) w →
        (phaseWithRoot a u h R lam ε w
          (curvedRoot a b χ w)).re ≤
            -(firstModeAiryDecay stop.Q*
              ε*(ε^8)^(3/2:ℝ)))) :
    let K := firstModeCircleModelCap η B G L
    ∃ T : D7CircleTrace
      (q:ℝ) (ε^8)
      (firstModeAiryDecay stop.Q) ε
      stop.Q.V⁻¹ K
      (Real.exp (G/2)) (Real.exp G),
      ‖conj w-(stop.E false).chart.tip‖ =
        (stop.E false).ρ ∧
      d7CircleMatching T false =
        firstModeStoppedCircleMatching
          stop q a b u h R lam d ε χ true w ∧
      d7CircleMatching T true =
        firstModeStoppedCircleMatching
          stop q a b u h R lam d ε χ
          false (conj w) := by

  classical

  intro K

  let ρ := ε^8

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let chart := stop.F true

  let PU :=
    firstModeUpperCircleValue
      (q:ℝ) ρ a b d χ chart φ

  let Nu := firstModeOuterUnit a b d χ w
  let Nl := firstModeOuterUnit a b d χ (conj w)
  let Fhalf := firstModeHalfWeightUnit d w

  let l := chart w
  let θ := l.arg
  let ζ := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l

  let sector := d7CircleTableSector θ

  let inside :=
    decide (physicalSameRadiusExitWedge
      chart (cartPoint a b) Complex.I
      1 (2*ρ) w)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hρ : 0 < ρ := pow_pos he 8

  have hwA : ‖w-cartPoint a b‖ = ρ := by
    simpa only [hTip true,hRadius true,if_true]
      using hw

  have hConjTip :
      conj (cartPoint a b) =
        cartPoint a (-b) := by

    apply Complex.ext <;> simp

  have hwLower :
      ‖conj w-(stop.E false).chart.tip‖ =
        (stop.E false).ρ := by

    rw [hTip false,hRadius false]
    change ‖conj w - cartPoint a (-b)‖ = ε ^ 8
    rw [← hConjTip, ← map_sub, Complex.norm_conj]

    exact hwA

  obtain ⟨_,hNu,hNui,hF,hFi,hf⟩ :=
    firstMode_circle_value_caps
      HS hL hb3 hρ hρb hρr hwA hoff

  have hTable :=
    d7Circle_upper_model_scaled_table_guards
      true hGeom.1 hqR

  have hθ : d7SectorAngle sector θ := by

    simpa only [d7UpperModelPoint,ite_true,
      sector,θ,l,chart]
      using hTable.2.2.1

  have hPolar : ζ = (‖ζ‖:ℂ)*d7Phase θ := by

    simpa only [d7UpperModelPoint,ite_true,
      ζ,θ,l,chart]
      using hTable.2.2.2

  have hInside :
      inside = true ↔
        physicalSameRadiusExitWedge
          chart (cartPoint a b) Complex.I
          1 (2*ρ) w := by

    simp only [inside,decide_eq_true_eq]

  have hPhase (H : inside = true) :
      (φ w).re ≤
        -(firstModeAiryDecay stop.Q*
          ε*ρ^(3/2:ℝ)) :=
    hGeom.2.2 (hInside.mp H)

  have hReflect :
      (Nl : Mat) =
        d7Reflection false (Nu : Mat) :=
    firstModeOuterUnit_reflection
      HS hd hEven hoff

  have hPU :
      PU w =
        d7ShiftExit inside
          (d7PhysicalParametrix
            Nu Fhalf sector ζ θ)
          (d7ExitCoefficient
            (firstModePrefactor d w)
            (φ w) (q:ℝ)) := rfl

  have hPL :
      lowerParametrixReflection PU (conj w) =
        d7Reflection false
          (d7ShiftExit inside
            (d7PhysicalParametrix
              Nu Fhalf sector ζ θ)
            (d7ExitCoefficient
              (firstModePrefactor d w)
              (φ w) (q:ℝ))) := by

    rw [lowerParametrixReflection_at_conj,
      ←hPU]

    simp [d7Reflection,d7ReflectionGauge,
      d7EntryConj]

  let T : D7CircleTrace
      (q:ℝ) ρ
      (firstModeAiryDecay stop.Q) ε
      stop.Q.V⁻¹ K
      (Real.exp (G/2)) (Real.exp G) :=
    {
      Nu := Nu
      Nl := Nl
      F := Fhalf

      S := sector
      z := ζ
      l := l
      θ := θ

      f := firstModePrefactor d w
      φ := φ w
      inside := inside

      Pl := lowerParametrixReflection PU (conj w)

      hscale := rfl
      hl := hGeom.2.1
      hθ := hθ
      hpolar := hPolar

      hNu := hNu
      hNui := hNui
      hF := hF
      hFi := hFi
      hf := hf

      hphase := hPhase
      hNl := hReflect
      hPl := hPL
    }

  refine ⟨T,hwLower,?_,?_⟩

  · rfl
  · rfl

/-- A common, explicitly derived Ap=Am. -/
def firstModeCircleJumpConstant
    (Q : Scales) (η B G L : ℝ) : ℝ :=
  2*d7CircleConstant Q.V⁻¹
    (firstModeCircleModelCap η B G L)
    (Real.exp (G/2)) (Real.exp G)

/-- Apply the verified D7 theorem to the
    literal paired matching matrices.

    The output covers both orientations
    of each physical circle. -/
theorem firstMode_stopped_circle_bounds
    (stop : D10ActualStoppedContour)
    (q : ℕ)
    (a b u h R lam d ε η B G L : ℝ)
    (χ : ℝ → ℝ) (w : ℂ)
    (budget : D7CircleBudget
      (q:ℝ) (ε^8)
      (firstModeAiryDecay stop.Q) ε
      stop.Q.V⁻¹
      (firstModeCircleModelCap η B G L)
      (Real.exp (G/2)) (Real.exp G))
    (T : D7CircleTrace
      (q:ℝ) (ε^8)
      (firstModeAiryDecay stop.Q) ε
      stop.Q.V⁻¹
      (firstModeCircleModelCap η B G L)
      (Real.exp (G/2)) (Real.exp G))
    (hU : d7CircleMatching T false =
      firstModeStoppedCircleMatching
        stop q a b u h R lam d ε χ true w)
    (hD : d7CircleMatching T true =
      firstModeStoppedCircleMatching
        stop q a b u h R lam d ε χ
        false (conj w))
    (reverse : Bool) :
    let A := firstModeCircleJumpConstant
      stop.Q η B G L
    ‖firstModeStoppedCircleJump
      stop q a b u h R lam d ε χ
      true reverse w-1‖
        ≤ A/((q:ℝ)*(ε^8)^2) ∧
    ‖firstModeStoppedCircleJump
      stop q a b u h R lam d ε χ
      false reverse (conj w)-1‖
        ≤ A/((q:ℝ)*(ε^8)^2) := by

  intro A

  have h₁ :=
    d7_circle_jump_bound T budget false reverse

  have h₂ :=
    d7_circle_jump_bound T budget true reverse

  unfold d7CircleJump at h₁ h₂

  rw [hU] at h₁
  rw [hD] at h₂

  unfold firstModeStoppedCircleJump

  constructor

  · exact h₁.trans_eq (by
      unfold A firstModeCircleJumpConstant
      ring)

  · exact h₂.trans_eq (by
      unfold A firstModeCircleJumpConstant
      ring)

end
end Nuttall.DeficitII
