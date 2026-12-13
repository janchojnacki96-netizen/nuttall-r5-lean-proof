import Nuttall.DeficitIIFirstModeLensJump
import Nuttall.DeficitIIFirstModeNormalizedDecay
import Nuttall.DeficitIIFirstModeD7FarField
import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory Bornology
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Topology Matrix Matrix.Norms.Operator BigOperators

noncomputable section

set_option autoImplicit false

abbrev FirstModeArc
    (G : D10ActualStoppedContour) :=
  D8StoppedArcIndex G.E G.N G.R

abbrev firstModeNativeSource
    (G : D10ActualStoppedContour) :=
  d10StoppedSource G.E G.N G.R

/-- The original native boundary receipts
    with the new arbitrary-radius scalar budget.

    There is no field asserting H = 0,
    determinant nonvanishing, or invertibility. -/
structure FirstModeNativeReceipts
    (G : D10ActualStoppedContour)
    (q ρ : ℝ) (H : ℂ → D8Row) where

  circle : Bool → ℝ

  kind : Bool → D8StoppedLipParent →
    D8StoppedContinuationDirection

  hCircle : ∀ tip,
    circle tip = 1 ∨ circle tip = -1

  T : ℝ → ℝ → CauchyPaddedBlocks (FirstModeArc G)

  aL : ℝ
  aV : ℝ
  Ap : ℝ
  Am : ℝ
  BL : ℝ
  BV : ℝ
  C : ℝ
  B : ℝ

  certificate :
    D8StoppedArcMatrixCertificate
      G.E G.N G.R circle kind
      ((C^2*B)*(ρ^2)⁻¹) T

  budget :
    D9ScalarBudget
      q ρ aL aV Ap Am BL BV (C^2*B)

  κ : ℕ → ℝ

  hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))

  Hplus : FirstModeArc G → ℝ → D8Row

  Hminus : FirstModeArc G → ℝ → D8Row

  Δ : FirstModeArc G → ℝ → D8JumpMatrix

  hCases :
    ∀ i, ∀ᵐ s ∂volume.restrict
      (firstModeNativeSource G i).support,
        d9FourJumpBounds
          q ρ aL aV Ap Am BL BV ‖Δ i s‖

  hAnch :
    ∀ i j, i ≠ j →
      ∀ᵐ s ∂volume.restrict
        (firstModeNativeSource G i).support,
          (firstModeNativeSource G i).point s ∉
            (firstModeNativeSource G j).closedSource

  hMiss :
    ∀ i, ∀ᵐ s ∂volume.restrict
      (firstModeNativeSource G i).support,
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
          ∀ᶠ h in 𝓝[>] (0:ℝ),
            d10StoppedProbe circle kind τ h i s
              ∉ G.Sasm

  hFin :
    ∀ i, MemLp (Hminus i) 2
      (volume.restrict
        (firstModeNativeSource G i).support)

  hMeas :
    ∀ i, AEStronglyMeasurable (Δ i)
      (volume.restrict
        (firstModeNativeSource G i).support)

  hRep :
    ∀ (k : Fin 2) z, z ∉ G.Sasm →
      (H z).ofLp k =
        ∑ j, ∫ s in
          (firstModeNativeSource G j).support,
            (cauchyArcCauchyScale
              (d10StoppedOrientation circle kind j : ℂ) *
              ((firstModeNativeSource G j).tangent s /
                ((firstModeNativeSource G j).point s-z))) *
              (d8RowMul
                (Hminus j s) (Δ j s)).ofLp k

  hPlus :
    ∀ i (k : Fin 2),
      ∀ᵐ s ∂volume.restrict
        (firstModeNativeSource G i).support,
          Tendsto
            (fun n =>
              (H (d10StoppedProbe
                circle kind 1 (κ n) i s)).ofLp k)
            atTop (𝓝 ((Hplus i s).ofLp k))

  hMinus :
    ∀ i (k : Fin 2),
      ∀ᵐ s ∂volume.restrict
        (firstModeNativeSource G i).support,
          Tendsto
            (fun n =>
              (H (d10StoppedProbe
                circle kind (-1) (κ n) i s)).ofLp k)
            atTop (𝓝 ((Hminus i s).ofLp k))

  hJump :
    ∀ i, ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ (firstModeNativeSource G i).support →
        Hplus i s =
          d8RowMul (Hminus i s) (1+Δ i s)

/-- Actual native D9 contraction.
    All boundary data refer to the same H. -/
theorem FirstModeNativeReceipts.vanish
    {G : D10ActualStoppedContour}
    {q ρ : ℝ} {H : ℂ → D8Row}
    (D : FirstModeNativeReceipts G q ρ H) :
    ∀ z ∉ G.Sasm, H z = 0 := by

  exact
    d9_native_literal_vanish_of_budget
      G.E G.N G.R
      D.circle D.kind D.hCircle D.T
      D.certificate D.budget
      D.κ D.hκ G.Sasm H
      D.Hplus D.Hminus D.Δ
      D.hCases D.hAnch D.hMiss
      D.hFin D.hMeas D.hRep
      D.hPlus D.hMinus D.hJump

/-- One physical rank, with the stopped
    geometry fixed BEFORE choosing a singular
    coefficient vector.

    The common weight parameters are external
    indices, so they cannot silently change
    between p and p-1. -/
structure FirstModeRankInput
    (q p : ℕ) (d ε x₀ : ℝ) where

  G : D10ActualStoppedContour

  a : ℝ
  b : ℝ
  u : ℝ
  h : ℝ
  R : ℝ
  lam : ℝ

  Xr : ℝ
  L : ℝ
  Kmax : ℝ

  χ : ℝ → ℝ
  ell : ℂ

  hu : 0 < u
  hh : 0 < h
  hb₂ : b^2 = 4*u*h

  hDegree : (q:ℝ)*lam = (p:ℝ)

  hL : 0 ≤ L

  heM : ε*(|a|+1) ≤ 2

  graph :
    SzegoData a b Xr L 1
      χ (deriv χ) (fun z : ℂ => z) univ

  cutSlit :
    curvedCut b χ ⊆ Complex.slitPlane

  cutBound :
    ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax

  radius_eq :
    ∀ tip : Bool, (G.E tip).ρ = ε^8

  tip_eq :
    ∀ tip : Bool,
      (G.E tip).chart.tip =
        cartPoint a (if tip then b else -b)

  monomial_integrable :
    ∀ j : ℕ,
      Integrable
        (firstModeMonomialDensity
          q j a b d ε χ)

  monomial_transport :
    ∀ j : ℕ,
      (∫ y, firstModeMonomialDensity
        q j a b d ε χ y) =
      (2*(Real.pi:ℂ)*I) *
        normalizedStraightMoment
          (firstModeWeight q d ε) x₀ j

namespace FirstModeRankInput

variable {q p : ℕ} {d ε x₀ : ℝ}

/-- The exact B14 stopped row, at rho = eps^8. -/
def stoppedH
    (D : FirstModeRankInput q p d ε x₀)
    (c : Fin p → ℂ) : ℂ → D8Row :=
  firstModeStoppedH
    D.G q p D.a D.b D.u D.h D.R D.lam
    d ε (ε^8) D.χ c D.ell

/-- Literal signed D7 far field. -/
def FarField
    (D : FirstModeRankInput q p d ε x₀)
    (c : Fin p → ℂ) : Prop :=
  ∃ RF KF : ℝ, 0 < RF ∧ 0 ≤ KF ∧
    ∀ w : ℂ, RF ≤ ‖w‖ →
      w ∉ range
        (physicalMomentPoint D.a D.b D.χ) →
      ‖firstModeY₂ q p D.a D.b d ε D.χ c w‖
        ≤ KF/‖w‖^(p+1)

/-- Both normalized homogeneous coordinates. -/
def NormalizedDecay
    (D : FirstModeRankInput q p d ε x₀)
    (c : Fin p → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ w : ℂ in cocompact ℂ,
      w ∉ range
        (physicalMomentPoint D.a D.b D.χ) →
      ‖(firstModeNormalizedRow
        q p D.a D.b D.u D.h D.R D.lam
        d ε D.χ c D.ell w).1‖ ≤ C/‖w‖ ∧
      ‖(firstModeNormalizedRow
        q p D.a D.b D.u D.h D.R D.lam
        d ε D.χ c D.ell w).2‖ ≤ C/‖w‖

/-- The remaining physical boundary task.

    The callback receives the actual singular
    coefficient, literal zero moments, verified
    signed D7 and normalized decay.

    It must construct the native receipts for
    exactly D.stoppedH c. -/
def BoundaryReady
    (D : FirstModeRankInput q p d ε x₀) : Prop :=
  ∀ c : Fin p → ℂ, c ≠ 0 →
    FirstModeLiteralMomentZero
      q p D.a D.b d ε D.χ c →
    Integrable
      (firstModeSourceDensity
        q p D.a D.b d ε D.χ c) →
    D.FarField c →
    D.NormalizedDecay c →
    Nonempty
      (FirstModeNativeReceipts
        D.G (q:ℝ) (ε^8) (D.stoppedH c))

/-- Terminal homogeneous nonzero implication.

    B11 supplies the candidate coefficient.
    B12c supplies the actual signed D7 source.
    B14 supplies its normalization and exterior.
    B11's native D9 gives the contradiction.

    No orthogonal polynomial from an already
    invertible moment matrix is used. -/
theorem det_ne_zero
    (D : FirstModeRankInput q p d ε x₀)
    (hq : 0 < q)
    (hp : 0 < p)
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hReady : D.BoundaryReady) :
    (firstModeMomentMatrix q p d ε x₀).det
      ≠ 0 := by

  intro hdet

  obtain ⟨c,hc,hMom⟩ :=
    firstMode_literalMoments_of_det_zero
      D.monomial_integrable
      D.monomial_transport
      hdet

  have hD7 :=
    firstMode_source_D7_farField
      hq hd he D.graph.height_pos D.heM
      D.hL D.graph.graph_cont
      ⟨D.graph.left_end,D.graph.right_end⟩
      D.graph.graph_deriv_bound
      D.cutSlit D.cutBound c hMom

  have hI :
      Integrable
        (firstModeSourceDensity
          q p D.a D.b d ε D.χ c) :=
    hD7.1

  have hFar : D.FarField c := by

    simpa only [FarField,firstModeY₂,
      firstModeSourceDensity]
      using hD7.2

  have hU : D.NormalizedDecay c :=
    firstModeNormalizedRow_decay_signed
      hp D.hu D.hh D.hb₂ D.hDegree
      D.graph c D.ell hFar

  obtain ⟨Receipts⟩ :=
    hReady c hc hMom hI hFar hU

  have hZero :
      ∀ w ∉ D.G.Sasm, D.stoppedH c w = 0 :=
    Receipts.vanish

  have hExterior :=
    firstModeStoppedH_real_exterior
      D.G q p D.a D.b D.u D.h D.R D.lam
      d ε (ε^8) D.χ c D.ell
      D.graph.graph_cont

  exact
    firstMode_false_of_d9_and_exterior
      hc hZero hExterior

end FirstModeRankInput

/-- The actual two neighbouring determinants,
    with identical q, d, epsilon and initial
    Mellin line, but their own saddle geometry. -/
theorem firstMode_adjacent_det_ne_zero
    {q p : ℕ} {d ε x₀ : ℝ}
    (hq : 0 < q)
    (hp : 2 ≤ p)
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (Dplus :
      FirstModeRankInput q p d ε x₀)
    (Dminus :
      FirstModeRankInput q (p-1) d ε x₀)
    (hPlus : Dplus.BoundaryReady)
    (hMinus : Dminus.BoundaryReady) :
    (firstModeMomentMatrix q p d ε x₀).det
      ≠ 0 ∧
    (firstModeMomentMatrix q (p-1) d ε x₀).det
      ≠ 0 := by

  exact
    ⟨Dplus.det_ne_zero hq (by omega)
        hd he hPlus,
     Dminus.det_ne_zero hq (by omega)
        hd he hMinus⟩

end
end Nuttall.DeficitII
