import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIIFirstModeSzego
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Nuttall.DeficitIAiryActualCircleValueFields
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

/-- Genuine unit of the first-mode outer model.
    Its inverse is literally B11's inverse. -/
def firstModeOuterUnit
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ := by

  let Dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  let γ := curvedGamma a b χ w

  let Dw :=
    szegoFunction a b χ (deriv χ)
      (firstModeLog d) w

  have H :=
    outerModel_inverse Dinf γ Dw
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)

  exact
    ⟨outerModel Dinf γ Dw,
     outerModelInv Dinf γ Dw,
     H.1,H.2⟩

theorem firstModeOuterUnit_inverse
    (a b d : ℝ) (χ : ℝ → ℝ) (w : ℂ) :
    (↑(firstModeOuterUnit a b d χ w)⁻¹ :
      Matrix (Fin 2) (Fin 2) ℂ) =
      firstModeOuterModelInv a b d χ w :=
  rfl

/-- Half-weight unit with the first-mode
    principal log, rather than weightLog. -/
def firstModeHalfWeightUnit
    (d : ℝ) (w : ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ := by

  let t := Complex.exp (firstModeLog d w/2)

  have H :=
    d7Weight_inverse_pair
      t (Complex.exp_ne_zero _)

  exact ⟨d7Weight t,d7WeightInverse t,H.1,H.2⟩

theorem firstModeHalfWeight_sq
    {d : ℝ} {w : ℂ}
    (hw : w ∈ firstModeLogDomain d) :
    Complex.exp (firstModeLog d w/2)^2 =
      firstModePrefactor d w := by

  rw [pow_two,←Complex.exp_add,
    show firstModeLog d w/2 +
      firstModeLog d w/2 =
        firstModeLog d w by ring]

  exact exp_firstModeLog hw

/-- Same lower shear as in Part I, using
    the literal F-prefactor and B11 row. -/
def firstModeLensRow
    (region : Option Bool)
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) : Fin 2 → ℂ :=
  let U :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell w
  let φ :=
    phaseWithRoot a u h R lam ε w
      (curvedRoot a b χ w)
  ![
    U.1+U.2*
      physicalSLensCoefficient region q
        (firstModePrefactor d w) φ,
    U.2
  ]

/-- The upper Airy value with the original
    table, exit wedge and physical chart.

    Only the literal weight-dependent units
    and exit coefficient are changed. -/
def firstModeUpperCircleValue
    (q ρ a b d : ℝ)
    (χ : ℝ → ℝ)
    (chart φ : ℂ → ℂ)
    (w : ℂ) : Mat := by

  classical

  let l := chart w
  let θ := l.arg
  let ζ := ((q^(2/3:ℝ):ℝ):ℂ)*l

  let sector := d7CircleTableSector θ

  let N := firstModeOuterUnit a b d χ w

  let Fhalf := firstModeHalfWeightUnit d w

  let inside :=
    decide
      (physicalSameRadiusExitWedge
        chart (cartPoint a b)
        Complex.I 1 (2*ρ) w)

  exact
    d7ShiftExit inside
      (d7PhysicalParametrix N Fhalf sector ζ θ)
      (d7ExitCoefficient
        (firstModePrefactor d w) (φ w) q)

def firstModeLipRawRow
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell : ℂ) (region : Option Bool)
    (w : ℂ) : D8Row :=
  WithLp.toLp 2
    (firstModeLensRow
      region q p a b u h R lam d ε χ c ell w
      ᵥ* firstModeOuterModelInv a b d χ w)

/-- Exact compatibility with the terminal
    exterior row already defined in B11. -/
theorem firstModeLipRawRow_none_coordinates
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) :
    let H :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell none w
    (H.ofLp 0,H.ofLp 1) =
      firstModeExteriorRow
        q p a b u h R lam d ε χ c ell w := by

  let U :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell w

  let N := firstModeOuterModelInv a b d χ w

  have hU :
      firstModeLensRow none
        q p a b u h R lam d ε χ c ell w =
          ![U.1,U.2] := by
    simp [firstModeLensRow,
      physicalSLensCoefficient,U]

  have hVec :
      ((![U.1,U.2] ᵥ* N) 0,
        (![U.1,U.2] ᵥ* N) 1) =
      (U.1*N 0 0+U.2*N 1 0,
        U.1*N 0 1+U.2*N 1 1) := by
    simp [Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_two]

  simpa only [firstModeLipRawRow,
    WithLp.ofLp_toLp,hU,
    firstModeExteriorRow,U,N]
    using hVec

/-- Actual stopped selector on exactly the
    geometry already provided by D.

    No new chart, curvature, bank or
    contour is introduced. -/
def firstModeStoppedH
    (G : D10ActualStoppedContour)
    (q p : ℕ)
    (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) : D8Row :=

  let φ := fun z : ℂ =>
    phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)

  let PU :=
    firstModeUpperCircleValue
      (q:ℝ) ρ a b d χ (G.F true) φ

  let inner (tip : Bool) :=
    WithLp.toLp 2
      (firstModeLensRow
        (endpointCircleLensRegion tip (G.F tip w))
        q p a b u h R lam d ε χ c ell w
        ᵥ*
        (if tip then PU w else
          lowerParametrixReflection PU w)⁻¹)

  if ‖w-(G.E false).chart.tip‖ < (G.E false).ρ
    then inner false
  else if ‖w-(G.E true).chart.tip‖ < (G.E true).ρ
    then inner true
  else
    firstModeLipRawRow
      q p a b u h R lam d ε χ c ell
      (d8ActualStoppedOuterLensLabel
        G.E G.Q ρ G.F χ w) w

/-- Outside both disks only the existing
    geometric outer label is used. -/
theorem firstModeStoppedH_outer
    (G : D10ActualStoppedContour)
    (q p : ℕ)
    (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell : ℂ) {w : ℂ}
    (hw : ∀ tip : Bool,
      (G.E tip).ρ ≤ ‖w-(G.E tip).chart.tip‖) :
    firstModeStoppedH
      G q p a b u h R lam d ε ρ χ c ell w =
    firstModeLipRawRow
      q p a b u h R lam d ε χ c ell
      (d8ActualStoppedOuterLensLabel
        G.E G.Q ρ G.F χ w) w := by

  simp only [firstModeStoppedH,
    if_neg (not_lt_of_ge (hw false)),
    if_neg (not_lt_of_ge (hw true))]

/-- Cofinal real exterior for the same
    stopped geometry and the same coefficient.

    The proof only reuses the geometric
    classification of Part I. -/
theorem firstModeStoppedH_real_exterior
    (G : D10ActualStoppedContour)
    (q p : ℕ)
    (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell : ℂ)
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    ∀ᶠ x : ℝ in atTop,
      let w := (x:ℂ)
      w ∉ G.Sasm ∧
      ((firstModeStoppedH
        G q p a b u h R lam d ε ρ χ c ell w).ofLp 0,
       (firstModeStoppedH
        G q p a b u h R lam d ε ρ χ c ell w).ofLp 1) =
      firstModeExteriorRow
        q p a b u h R lam d ε χ c ell w := by

  obtain ⟨X,_,hTail,_⟩ :=
    d8ActualStoppedContour_positive_real_exterior_tail
      G.E G.N G.R G.Lip
      G.hLip G.hOut hχ G.hSasm

  let C :=
    max (G.E false).chart.tip.re
      (G.E true).chart.tip.re

  let M :=
    max G.Q.R
      (max (G.E false).ρ (G.E true).ρ)

  let T :=
    max (M+C)
      (d8ActualStoppedLensMiddleAbscissa
        G.E G.Q ρ χ true 0)

  filter_upwards
    [eventually_ge_atTop X,
     eventually_gt_atTop T]
    with x hX hT

  have hS := (hTail x (mem_Ici.mpr hX)).1

  change (x:ℂ) ∉
    G.Sasm ∪
      ((⋃ i, Metric.closedBall
        (G.E i).chart.tip (G.E i).ρ) ∪
        curvedCut b χ) at hS

  have hNorm (tip : Bool) :
      M ≤ ‖(x:ℂ)-(G.E tip).chart.tip‖ := by

    have hC : (G.E tip).chart.tip.re ≤ C := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _

    have hLarge : M+C ≤ x :=
      (le_max_left _ _).trans hT.le

    have hRe :=
      Complex.re_le_norm
        ((x:ℂ)-(G.E tip).chart.tip)

    rw [Complex.sub_re,Complex.ofReal_re] at hRe

    linarith only [hC,hLarge,hRe]

  have hRadius (tip : Bool) :
      (G.E tip).ρ ≤
        ‖(x:ℂ)-(G.E tip).chart.tip‖ := by

    have hM :
        (G.E tip).ρ ≤
          max (G.E false).ρ (G.E true).ρ := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _

    exact hM.trans
      ((le_max_right _ _).trans (hNorm tip))

  have hLabel :=
    d8ActualStoppedOuterLensLabel_real_none
      G.E G.Q G.F ρ χ
      (fun tip =>
        (le_max_left _ _).trans (hNorm tip))
      ((le_max_right _ _ : _ ≤ T).trans_lt hT)

  refine ⟨fun hz => hS (Or.inl hz),?_⟩

  rw [firstModeStoppedH_outer
    G q p a b u h R lam d ε ρ χ c ell hRadius,
    hLabel]

  exact
    firstModeLipRawRow_none_coordinates
      q p a b u h R lam d ε χ c ell (x:ℂ)

end
end Nuttall.DeficitII
