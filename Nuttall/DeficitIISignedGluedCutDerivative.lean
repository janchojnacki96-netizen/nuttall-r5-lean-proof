import Nuttall.DeficitIISignedSharedSelector
import Nuttall.DeficitIISignedCentralSlope
import Nuttall.DeficitIPhysicalChartInwardCollar
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity
open scoped Topology

noncomputable section

/-- Full derivatives of the SAME A42 selector.

At both joins the central identity holds on
an ambient open neighborhood.

Away from the joins, use the actual derivatives
of the supplied inward graph certificates. -/
theorem d67_shared_selector_derivatives
    {a b θ η T mx my V B : ℝ}
    {γlo vlo wlo γhi vhi whi : ℝ → ℂ}

    (Glo : PhysicalInwardGraphCertificate
      γlo vlo wlo
      (endpointPoint a b (-1))
      (-1) T mx my V B)

    (Ghi : PhysicalInwardGraphCertificate
      γhi vhi whi
      (endpointPoint a b 1)
      1 T mx my V B)

    (hb : 0 < b)
    (hbθ : 0 ≤ b*θ)
    (hOverlap : b*θ < η)
    (hηb : η ≤ b)
    (hηG : η ≤ my*(T/2))

    (χ χ₁ : ℝ → ℝ) :

    let d := (b*θ+η)/2
    let jL := -b+d
    let jU := b-d

    let f :=
      a28SharedSelector b d Glo.X Ghi.X χ

    -- The exact A28/A42 collar identities.
    (∀ t ∈ Ico 0 η,
      f (-b+t) = Glo.X t ∧
      f (b-t) = Ghi.X t) →

    -- The actual OPEN central agreement.
    EqOn f χ
      (Ioo (-(b*(1-θ))) (b*(1-θ))) →

    -- Existing A30 receipt, retained by A42.
    (∀ y ∈ Icc jL jU,
      HasDerivAt χ (χ₁ y) y) →

    -- Both actual joining points.
    HasDerivAt f (χ₁ jL) jL ∧
    HasDerivAt f (χ₁ jU) jU ∧

    -- Exact differentiability input for D63.
    ∀ y ∈ Ioo (-b) b,
      HasDerivAt f (deriv f y) y := by

  intro d jL jU f
    hCollars hCentralEq hCentral

  have hdLo : b*θ < d := by
    dsimp only [d]
    linarith only [hOverlap]

  have hdHi : d < η := by
    dsimp only [d]
    linarith only [hOverlap]

  have hdB : d < b :=
    hdHi.trans_le hηb

  have hLU : jL ≤ jU := by
    dsimp only [jL,jU]
    linarith only [hdB]

  -- The CLOSED central interval lies strictly
  -- inside the OPEN agreement interval.
  have hCentralInterior (y : ℝ)
      (hy : y ∈ Icc jL jU) :

      y ∈ Ioo
        (-(b*(1-θ)))
        (b*(1-θ)) := by

    have hl := hy.1
    have hu := hy.2

    dsimp only [jL,jU] at hl hu

    exact ⟨
      by nlinarith only [hl,hdLo],
      by nlinarith only [hu,hdLo]⟩

  -- Both joining points are covered here.
  -- No one-sided derivative argument.
  have hCenterDeriv (y : ℝ)
      (hy : y ∈ Icc jL jU) :

      HasDerivAt f (χ₁ y) y := by

    have hLocal : f =ᶠ[𝓝 y] χ := by

      filter_upwards [
        isOpen_Ioo.mem_nhds
          (hCentralInterior y hy)]
        with t ht

      exact hCentralEq ht

    exact (hCentral y hy).congr_of_eventuallyEq
      hLocal

  -- Exact OPEN agreement with the lower
  -- inward graph, on (-b,-b+eta).
  have hLowerEq :

      EqOn f
        (fun y => Glo.X (y+b))
        (Ioo (-b) (-b+η)) := by

    intro y hy

    have ht : y+b ∈ Ico 0 η :=
      ⟨by linarith only [hy.1],
       by linarith only [hy.2]⟩

    have J := (hCollars (y+b) ht).1

    rw [show -b+(y+b) = y by ring] at J

    exact J

  -- Exact OPEN agreement with the upper
  -- inward graph, on (b-eta,b).
  have hUpperEq :

      EqOn f
        (fun y => Ghi.X (b-y))
        (Ioo (b-η) b) := by

    intro y hy

    have ht : b-y ∈ Ico 0 η :=
      ⟨by linarith only [hy.2],
       by linarith only [hy.1]⟩

    have J := (hCollars (b-y) ht).2

    rw [show b-(b-y) = y by ring] at J

    exact J

  -- Lower physical collar:
  -- the inward height increases with y.
  have hLowerDeriv (y : ℝ)
      (hy : y ∈ Ioo (-b) (-b+η)) :

      HasDerivAt f (Glo.X₁ (y+b)) y := by

    have ht : y+b ∈ Icc 0 (my*(T/2)) :=
      ⟨by linarith only [hy.1],
       by linarith only [hy.2,hηG]⟩

    have hD := (Glo.first (y+b) ht).1

    have hComp :
        HasDerivAt
          (fun t : ℝ => Glo.X (t+b))
          (Glo.X₁ (y+b)) y := by

      simpa only [Function.comp_def,mul_one]
        using hD.comp y
          ((hasDerivAt_id' y).add_const b)

    have hLocal :
        f =ᶠ[𝓝 y]
          (fun t : ℝ => Glo.X (t+b)) := by

      filter_upwards [
        isOpen_Ioo.mem_nhds hy]
        with t ht'

      exact hLowerEq ht'

    exact hComp.congr_of_eventuallyEq hLocal

  -- Upper physical collar:
  -- the inward height decreases with y.
  have hUpperDeriv (y : ℝ)
      (hy : y ∈ Ioo (b-η) b) :

      HasDerivAt f (-(Ghi.X₁ (b-y))) y := by

    have ht : b-y ∈ Icc 0 (my*(T/2)) :=
      ⟨by linarith only [hy.2],
       by linarith only [hy.1,hηG]⟩

    have hD := (Ghi.first (b-y) ht).1

    have hComp :
        HasDerivAt
          (fun t : ℝ => Ghi.X (b-t))
          (-(Ghi.X₁ (b-y))) y := by

      simpa only [
        Function.comp_def,mul_neg,mul_one]
        using hD.comp y
          ((hasDerivAt_id' y).const_sub b)

    have hLocal :
        f =ᶠ[𝓝 y]
          (fun t : ℝ => Ghi.X (b-t)) := by

      filter_upwards [
        isOpen_Ioo.mem_nhds hy]
        with t ht'

      exact hUpperEq ht'

    exact hComp.congr_of_eventuallyEq hLocal

  -- Export the actual derivatives
  -- at BOTH joining points.
  refine ⟨
    hCenterDeriv jL (left_mem_Icc.mpr hLU),
    hCenterDeriv jU (right_mem_Icc.mpr hLU),
    ?_⟩

  intro y hy

  have hDiff : DifferentiableAt ℝ f y := by

    by_cases hlo : y < jL

    · have hJ : jL < -b+η := by
        dsimp only [jL]
        linarith only [hdHi]

      exact (hLowerDeriv y
        ⟨hy.1,hlo.trans hJ⟩).differentiableAt

    · by_cases hhi : jU < y

      · have hJ : b-η < jU := by
          dsimp only [jU]
          linarith only [hdHi]

        exact (hUpperDeriv y
          ⟨hJ.trans hhi,hy.2⟩).differentiableAt

      · exact (hCenterDeriv y
          ⟨le_of_not_gt hlo,
           le_of_not_gt hhi⟩).differentiableAt

  exact hDiff.hasDerivAt

end
end Nuttall.DeficitII
