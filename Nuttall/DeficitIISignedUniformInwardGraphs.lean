import Nuttall.DeficitIISignedUniformEndpointData
import Nuttall.DeficitIISignedInwardGraph
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.RightStripBoundary

noncomputable section

set_option autoImplicit false

/-- Uniform actual inward graphs.

    All numerical constants are selected
    before the physical saddle and sign.

    A39 supplies the actual inverse and
    cubic phase identity.
    A38 constructs the actual graph.

    No central selector is assumed. -/
theorem a40_uniform_inward_graphs :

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

    0 < T ∧ 0 < mx ∧
    0 < my ∧ 0 < V ∧ 0 < B ∧

    ∀ {e lam σ : ℝ}
      (S : TempoA16Saddle e lam),

      0 ≤ e →
      e ≤ 1 →
      384*|S.a| ≤ e →
      (σ = 1 ∨ σ = -1) →

      let A := endpointPoint S.a S.b σ
      let c := 2*(A-(S.a:ℂ))
      let B₀ := endpointFactor S.b σ

      let H := endpointH c B₀
        (fun ξ => phaseM S.u S.h S.R e (A+ξ))

      let κ := (σ:ℂ)*(Real.pi:ℂ)*I
      let L := chartL H κ

      let Φ := physicalLocalPhase
        S.a S.u S.h S.R lam e A c B₀

      ∃ D : PhysicalEndpointInverseCertificate
          A L r s dlo dhi K,

      ∃ G : PhysicalInwardGraphCertificate
          (fun t => D.Z (-(t:ℂ)))
          (fun t => -D.Z₁ (-(t:ℂ)))
          (fun t => D.Z₂ (-(t:ℂ)))
          A σ T mx my V B,

      D.Z 0 = A ∧

      (∀ z ∈ ball (0:ℂ) τ,
        coverL H κ z^3 = -(3/4:ℂ)*Φ z) ∧

      (∀ t ∈ Icc 0 (my*(T/2)),
        L (D.Z (-(G.index t:ℂ))-A) =
          -(G.index t:ℂ)) ∧

      -- The actual A34 collar restriction.
      ∀ {η : ℝ},

        η ≤ S.b →
        η ≤ my*(T/2) →
        η ≤ τ^2/(2*(1+V/my)) →

        ∀ t ∈ Icc 0 η,

          S.a+(mx/V)*t ≤ G.X t ∧

          G.X t ≤ S.a+(V/my)*t ∧

          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            (G.X t) (σ*S.b-σ*t) = 0 := by

  -- Choose all inverse and phase constants
  -- before introducing the physical saddle.

  obtain ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,hData⟩ :=
    a39_uniform_endpoint_data

  refine ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,?_⟩

  intro μ T B mx my V

  have hμ : 0 < μ := by
    norm_num [μ]

  have hT : 0 < T := by
    unfold T physicalInwardRadius
      physicalInwardAccel
    positivity

  have hmx : 0 < mx := by
    unfold mx
    positivity

  have hmy : 0 < my := by
    unfold my
    positivity

  have hV : 0 < V := by
    unfold V
    positivity

  have hB : 0 < B := by
    unfold B physicalInwardAccel
    positivity

  refine ⟨hT,hmx,hmy,hV,hB,?_⟩

  -- Only now introduce the saddle and sign.

  intro e lam σ S he he1 hbudget hσ
    A c B₀ H κ L Φ

  -- A39: actual common inverse and phase.

  obtain ⟨_,hD,_,hCube⟩ :=
    hData S he he1 hbudget hσ

  obtain ⟨D⟩ := hD

  -- A38: construct the actual inward graph
  -- from precisely this inverse certificate.

  obtain ⟨_,_,_,_,G,hAnchor,hChart,hEnd⟩ :=
    a38_actual_signed_inward_graph
      (r:=r) (s:=s)
      (dlo:=dlo) (dhi:=dhi) (K:=K)
      S he he1 hbudget hσ
      hs hlo hhi hK.le D

  refine ⟨D,G,hAnchor,hCube,hChart,?_⟩

  -- Keep the common tau.
  -- No second radius is chosen here.

  intro η hηb hηG hηr

  exact hEnd
    (τ:=τ) (η:=η)
    hτ hηb hηG hηr hCube

end
end Nuttall.DeficitII
