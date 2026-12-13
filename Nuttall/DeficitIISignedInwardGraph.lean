import Nuttall.DeficitIISignedInwardSpeed
import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitIISignedUpperEndOverlap
import Nuttall.DeficitIISignedLowerEndOverlap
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

/-- Construct the actual signed inward graph
    from the quantitative inverse A20
    and the inward speed A37.

    The same constants apply to both signs.
    The literal phase receipt uses exactly
    the physical radius tau^2 from A35/A34. -/
theorem a38_actual_signed_inward_graph
    {e lam σ r s dlo dhi K : ℝ}

    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1)

    (hs : 0 < s)
    (hlo : 0 < dlo)
    (hhi : 0 < dhi)
    (hK : 0 ≤ K) :

    let A := endpointPoint S.a S.b σ
    let c := 2*(A-(S.a:ℂ))
    let B₀ := endpointFactor S.b σ

    let H := endpointH c B₀
      (fun ξ => phaseM S.u S.h S.R e (A+ξ))

    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ

    let Φ := physicalLocalPhase
      S.a S.u S.h S.R lam e A c B₀

    let μ : ℝ := 1/486
    let T := physicalInwardRadius s dlo dhi K μ
    let B := physicalInwardAccel dlo K

    let mx := μ*dhi⁻¹/2
    let my := dhi⁻¹/4
    let V := ((8/9)*dlo)⁻¹

    ∀ D : PhysicalEndpointInverseCertificate
        A L r s dlo dhi K,

      0 < T ∧ 0 < mx ∧
      0 < my ∧ 0 < V ∧

      ∃ G : PhysicalInwardGraphCertificate
        (fun t => D.Z (-(t:ℂ)))
        (fun t => -D.Z₁ (-(t:ℂ)))
        (fun t => D.Z₂ (-(t:ℂ)))
        A σ T mx my V B,

      D.Z 0 = A ∧

      (∀ t ∈ Icc 0 (my*(T/2)),
        L (D.Z (-(G.index t:ℂ))-A) =
          -(G.index t:ℂ)) ∧

      -- The actual A34 restriction.
      ∀ {τ η : ℝ},

        0 < τ →
        η ≤ S.b →
        η ≤ my*(T/2) →
        η ≤ τ^2/(2*(1+V/my)) →

        -- The literal A35 identity.
        (∀ z ∈ ball (0:ℂ) τ,
          coverL H κ z^3 = -(3/4:ℂ)*Φ z) →

        ∀ t ∈ Icc 0 η,

          S.a+(mx/V)*t ≤ G.X t ∧

          G.X t ≤ S.a+(V/my)*t ∧

          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            (G.X t) (σ*S.b-σ*t) = 0 := by

  intro A c B₀ H κ L Φ μ T B mx my V D

  -- A37: the actual oriented inverse speed.

  obtain ⟨hμ,_,_,_,hx,hy⟩ :=
    a37_actual_signed_inward_speed
      (r:=r) (s:=s)
      (dlo:=dlo) (dhi:=dhi) (K:=K)
      S he he1 hbudget hσ hhi D

  -- Existing Part I graph constructor.

  obtain ⟨G,hChart⟩ :=
    physicalEndpointInverseCertificate_inward_graph
      (μ:=μ) (σ:=σ)
      D hs hlo hhi hK hμ hσ hx hy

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

  have hAnchor :
      (fun t : ℝ => D.Z (-(t:ℂ))) 0 = A := by
    simpa using D.zero

  refine ⟨hT,hmx,hmy,hV,
    G,D.zero,hChart,?_⟩

  intro τ η hτ hηb hηG hηr hCube t ht

  -- Both literal endpoint receipts already
  -- establish the phase on the same collar.
  -- No new analytic continuation is used.

  rcases hσ with E | E

  · subst σ

    have J :=
      a23_upper_end_receipt
        (a:=S.a) (b:=S.b)
        (u:=S.u) (h:=S.h)
        (R:=S.R) (lam:=lam) (e:=e)
        S.b_pos hmx hmy hV hτ
        hηb hηG hηr
        G hAnchor
        (by simpa only [κ,Complex.ofReal_one]
          using hCube)
        hChart t ht

    simpa only [one_mul] using J

  · subst σ

    have J :=
      a24_lower_end_receipt
        (a:=S.a) (b:=S.b)
        (u:=S.u) (h:=S.h)
        (R:=S.R) (lam:=lam) (e:=e)
        S.b_pos hmx hmy hV hτ
        hηb hηG hηr
        G hAnchor hCube hChart t ht

    simpa only [neg_one_mul,sub_neg_eq_add]
      using J

end
end Nuttall.DeficitII
