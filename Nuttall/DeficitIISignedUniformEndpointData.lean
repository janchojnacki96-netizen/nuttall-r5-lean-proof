import Nuttall.DeficitIISignedEndpointUniformInverse
import Nuttall.DeficitIISignedUniformLiftedPhase

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter

noncomputable section

set_option autoImplicit false

/-- Common inverse and literal lifted phase.

    All six constants are chosen BEFORE
    the physical saddle and endpoint sign.

    A19 supplies the physical multiplier.
    A20 supplies the quantitative inverse.
    A35 supplies the exact cubic identity.

    No graph or new analytic estimate. -/
theorem a39_uniform_endpoint_data :

    ∃ r > 0, ∃ s > 0,
    ∃ dlo > 0, ∃ dhi > 0, ∃ K > 0,
    ∃ τ > 0,

    τ^2 ≤ r ∧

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

      (∀ z ∈ closedBall (0:ℂ) r,
        0 < (chartQ H z).re) ∧

      Nonempty
        (PhysicalEndpointInverseCertificate
          A L r s dlo dhi K) ∧

      AnalyticOnNhd ℂ Φ (ball 0 τ) ∧

      (∀ v ∈ ball (0:ℂ) τ,
        coverL H κ v^3 =
          -(3/4:ℂ)*Φ v) := by

  -- A20: choose the common inverse constants.

  obtain ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,K,hK,
    hInverse⟩ :=
    a20_uniform_signed_endpoint_inverse

  -- A35: use EXACTLY the A20 radius.

  obtain ⟨τ,hτ,hτr,hLifted⟩ :=
    a35_uniform_signed_lifted_phase hr

  refine ⟨r,hr,s,hs,dlo,hlo,dhi,hhi,
    K,hK,τ,hτ,hτr,?_⟩

  -- Only now choose the physical saddle.

  intro e lam σ S he he1 hbudget hσ
    A c B₀ H κ L Φ

  -- A19: actual physical parameter box.

  obtain ⟨_,_,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hR1 : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  -- A19: literal multiplier receipts.

  obtain ⟨hMA,hMB,_,_,hHlo⟩ :=
    a19_signed_endpoint_input
      S he he1 hbudget hσ

  -- A20: the SAME physical endpoint chart.

  obtain ⟨hQ,hD⟩ :=
    hInverse
      (a:=S.a) (b:=S.b)
      (u:=S.u) (h:=S.h)
      (R:=S.R) (e:=e) (σ:=σ)
      hb1 hb3 hR1 he1 hσ
      hMA hMB hHlo

  -- A35: the SAME H, kappa and phase,
  -- on the already selected common disk.

  have hPhase :=
    hLifted S he he1 hbudget hσ hQ

  refine ⟨hQ,hD,hPhase.1,?_⟩

  intro v hv

  exact (hPhase.2 v hv).2.2.2

end
end Nuttall.DeficitII
