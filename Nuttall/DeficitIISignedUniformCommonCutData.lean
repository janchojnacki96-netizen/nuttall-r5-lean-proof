import Nuttall.DeficitIISignedUniformInwardGraphs
import Nuttall.DeficitIISignedEndpointCompatibility
import Nuttall.DeficitIISignedCentralBracket
import Nuttall.DeficitIISignedCentralZero

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphRegular

noncomputable section

set_option autoImplicit false

/-- Uniform physical cut data BEFORE joining.

    A40: actual endpoint graphs.
    A34: common compatible collar constants.
    A32: actual physical central bracket.
    A33: unique literal central zero.

    Every numerical constant is chosen
    before the physical saddle.

    No global zero selector is assumed. -/
theorem a41_uniform_common_cut_data :

    ∃ r > 0, ∃ s > 0,
    ∃ dlo > 0, ∃ dhi > 0, ∃ K > 0,
    ∃ τ > 0,

    τ^2 ≤ r ∧

    let μ : ℝ := 1/486
    let T := physicalInwardRadius s dlo dhi K μ
    let B := physicalInwardAccel dlo K

    let mx := μ*dhi⁻¹/2
    let my := dhi⁻¹/4
    let V := ((8/9)*dlo)⁻¹

    let m := mx/V
    let L := V/my

    let η := min (1/2:ℝ)
      (min (my*(T/2))
        (τ^2/(2*(1+L))))

    let θ := η/6
    let ℓcap := min (1:ℝ) (m*θ/2)
    let Xmin := 1+L*η

    0 < T ∧ 0 < mx ∧
    0 < my ∧ 0 < V ∧ 0 < B ∧

    0 < m ∧ 0 < L ∧

    0 < η ∧ η ≤ 1/2 ∧
    η ≤ my*(T/2) ∧
    η ≤ τ^2/(2*(1+L)) ∧

    0 < θ ∧ θ < 1 ∧
    0 < ℓcap ∧

    ∃ ℓ X ρ : ℝ,

      0 < ℓ ∧ ℓ ≤ ℓcap ∧
      ℓ < X ∧ Xmin < X ∧
      0 < ρ ∧ ρ ≤ ℓ/2 ∧

      ∀ {e lam : ℝ}
        (S : TempoA16Saddle e lam),

        0 ≤ e →
        e ≤ 1 →
        384*|S.a| ≤ e →

        dist (a18Parameters S) a18P0 < ρ →

        let χ := a33CentralGraph S ℓ X

        let J :=
          Icc (-(S.b*(1-θ))) (S.b*(1-θ))

        -- A34: physical compatibility.
        |S.a| ≤ ℓ/2 ∧
        η ≤ S.b ∧
        S.b*θ < η ∧
        S.a ≤ ℓ ∧
        ℓ ≤ S.a+m*(S.b*θ) ∧
        S.a+L*η ≤ X ∧

        -- A33: the SAME central zero sheet.
        (∀ y ∈ J,
          ∃! x : ℝ,
            x ∈ Ioo ℓ X ∧
            boundaryRePhase
              S.a S.b S.u S.h S.R lam e
              x y = 0) ∧

        (∀ y ∈ J,
          χ y ∈ Ioo ℓ X ∧
          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            (χ y) y = 0) ∧

        (∀ y ∈ J,
          ℓ^2/(3*(X^2+9)) ≤
            (phaseDerivative
              S.a S.b S.u S.h S.R e
              (cartPoint (χ y) y)).re) ∧

        -- Actual endpoint graphs,
        -- with the SAME constants.
        ∀ σ : ℝ,

          (σ = 1 ∨ σ = -1) →

          let A := endpointPoint S.a S.b σ
          let c := 2*(A-(S.a:ℂ))
          let B₀ := endpointFactor S.b σ

          let H := endpointH c B₀
            (fun ξ =>
              phaseM S.u S.h S.R e (A+ξ))

          let κ := (σ:ℂ)*(Real.pi:ℂ)*I
          let Lc := chartL H κ

          let Φ := physicalLocalPhase
            S.a S.u S.h S.R lam e A c B₀

          ∃ D : PhysicalEndpointInverseCertificate
              A Lc r s dlo dhi K,

          ∃ G : PhysicalInwardGraphCertificate
              (fun t => D.Z (-(t:ℂ)))
              (fun t => -D.Z₁ (-(t:ℂ)))
              (fun t => D.Z₂ (-(t:ℂ)))
              A σ T mx my V B,

          (∀ z ∈ ball (0:ℂ) τ,
            coverL H κ z^3 = -(3/4:ℂ)*Φ z) ∧

          (∀ t ∈ Icc 0 (my*(T/2)),
            Lc (D.Z (-(G.index t:ℂ))-A) =
              -(G.index t:ℂ)) ∧

          ∀ t ∈ Icc 0 η,

            S.a+m*t ≤ G.X t ∧

            G.X t ≤ S.a+L*t ∧

            boundaryRePhase
              S.a S.b S.u S.h S.R lam e
              (G.X t) (σ*S.b-σ*t) = 0 := by

  -- A40: choose all common endpoint constants.

  obtain ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,
    hT,hmx,hmy,hV,hB,hGraphs⟩ :=
    a40_uniform_inward_graphs

  refine ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,?_⟩

  intro μ T B mx my V m L η θ ℓcap Xmin

  -- A34: no new choice of collar constants.

  obtain ⟨hm,hL,hη,hηhalf,hηG,hηr,
    hθ,hθ1,hcap,hCompat⟩ :=
    a34_physical_endpoint_compatibility
      (T:=T) (mx:=mx) (my:=my)
      (V:=V) (τ:=τ)
      hT hmx hmy hV hτ

  refine ⟨hT,hmx,hmy,hV,hB,
    hm,hL,hη,hηhalf,hηG,hηr,
    hθ,hθ1,hcap,?_⟩

  -- A32: select the central bracket
  -- with exactly the A34 anchor budgets.

  obtain ⟨ℓ,X,ρ,hℓ,hℓcap,hℓX,
    hXmin,hρ,hρℓ,hBracket⟩ :=
    a32_physical_central_bracket
      (θ:=θ) (ℓcap:=ℓcap)
      (Xmin:=Xmin)
      hθ hθ1 hcap

  refine ⟨ℓ,X,ρ,hℓ,hℓcap,hℓX,
    hXmin,hρ,hρℓ,?_⟩

  -- Only now introduce a physical saddle.

  intro e lam S he he1 hbudget hNear χ J

  obtain ⟨ha,hSigns⟩ :=
    hBracket S hNear

  obtain ⟨hηb,hOverlap,haℓ,
    hLower,hUpper⟩ :=
    hCompat S he1 hbudget
      hℓ hℓcap ha hXmin

  -- A33: unique zero in the SAME rectangle.

  have hZero :=
    a33_actual_central_zero
      S he hℓ hℓX ha hθ hSigns

  refine ⟨ha,hηb,hOverlap,haℓ,
    hLower,hUpper,
    hZero.1,hZero.2.1,hZero.2.2,?_⟩

  -- Actual endpoint graph for either sign.

  intro σ hσ A c B₀ H κ Lc Φ

  obtain ⟨D,G,_,hCube,hChart,hEnd⟩ :=
    hGraphs S he he1 hbudget hσ

  refine ⟨D,G,hCube,hChart,?_⟩

  -- Restrict to the COMMON physical collar,
  -- using the original tau^2 budget.

  exact hEnd
    (η:=η)
    hηb hηG hηr

end
end Nuttall.DeficitII
