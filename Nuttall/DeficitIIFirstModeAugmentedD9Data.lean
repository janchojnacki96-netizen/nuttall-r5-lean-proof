import Nuttall.DeficitIIFirstModeHomogeneousTerminal
import Nuttall.DeficitIIFirstModeHomogeneousJumpBudget

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
noncomputable section

/-- Boundary and small-norm data on the native directed sources.
The set A only restricts evaluation; it creates no new jump blocks.
The Cauchy representation is not assumed as a field. -/
structure FirstModeAugmentedD9Data
    (G : D10ActualStoppedContour)
    (q ρ : ℝ) (A : Set ℂ) (H : ℂ → D8Row) where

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
              ∉ A

  hFin :
    ∀ i, MemLp (Hminus i) 2
      (volume.restrict
        (firstModeNativeSource G i).support)

  hMeas :
    ∀ i, AEStronglyMeasurable (Δ i)
      (volume.restrict
        (firstModeNativeSource G i).support)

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


namespace FirstModeAugmentedD9Data

variable {G : D10ActualStoppedContour} {q ρ : ℝ} {A : Set ℂ} {H : ℂ → D8Row}

/-- Cauchy-band output required on the same row and evaluation domain. -/
def LiteralRepresentation (D : FirstModeAugmentedD9Data G q ρ A H) : Prop :=
  ∀ (k : Fin 2) z, z ∉ A →
      (H z).ofLp k =
        ∑ j, ∫ s in
          (firstModeNativeSource G j).support,
            (cauchyArcCauchyScale
              (d10StoppedOrientation D.circle D.kind j : ℂ) *
              ((firstModeNativeSource G j).tangent s /
                ((firstModeNativeSource G j).point s-z))) *
              (d8RowMul
                (D.Hminus j s) (D.Δ j s)).ofLp k

theorem jump_bound (D : FirstModeAugmentedD9Data G q ρ A H) :
    ∃ B : ℝ, ∀ i, ∀ᵐ s ∂volume.restrict (firstModeNativeSource G i).support,
      ‖D.Δ i s‖ ≤ B :=
  firstMode_homogeneous_jump_bound_of_d9_budget D.Δ D.budget D.hCases

theorem vanish (D : FirstModeAugmentedD9Data G q ρ A H)
    (hRep : D.LiteralRepresentation) :
    ∀ z ∉ A, H z = 0 :=
  d9_native_literal_vanish_of_budget G.E G.N G.R
    D.circle D.kind D.hCircle D.T D.certificate D.budget D.κ D.hκ A H
    D.Hplus D.Hminus D.Δ D.hCases D.hAnch D.hMiss D.hFin D.hMeas hRep
    D.hPlus D.hMinus D.hJump

end FirstModeAugmentedD9Data
end
end Nuttall.DeficitII
