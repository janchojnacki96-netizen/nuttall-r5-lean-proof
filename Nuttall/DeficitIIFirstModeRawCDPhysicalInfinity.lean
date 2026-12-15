import Nuttall.DeficitIIFirstModeRawCDLimits

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoLocalInfinity Nuttall.DeficitI.CurvedRoot
open scoped Matrix Topology
noncomputable section

/-- Feed the raw infinity constants directly from the actual monic
matrix on precisely the existing off-source filter.  The monic limit
is still an explicit input, not a proof of nonsingularity. -/
theorem c109_raw_cd_physical_infinity
    (stop : D10ActualStoppedContour)
    (q n : ℕ)

    {e Xr L η J G Kmax : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)

    {V W Z : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η J G
      χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e))
      V W Z)

    (hK : ∀ z ∈ curvedCut S.b χ,
      ‖z‖ ≤ Kmax)

    (hMid : ∀ y ∈ Icc
        (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true),

      y ∈ Icc (-S.b) S.b ∧

      ∀ bank : Bool,
        |d8ActualStoppedLensMiddleAbscissa
          stop.E stop.Q (e^8) χ bank y-χ y|
          ≤ max (stop.Q.c₁/stop.Q.m) 1*e^8) :

    let U (w : ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j =>
        (c81NormalizedCDRow
          q n S χ ℓ i w).ofLp j

    let F :=
      cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint S.a S.b χ))ᶜ)
    Tendsto U F (𝓝 1) →
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := fun i => cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun i w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    let Hinf : Fin 2 → D8Row :=
      fun i => WithLp.toLp 2 (fun j => (l i)⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
    (∀ i, Tendsto (raw i) F (𝓝 (Hinf i))) ∧
    (∀ i j, l i*(Hinf i).ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) ∧
    (∀ i, ‖l i‖*‖Hinf i‖ = 1) := by
  intro U F hU
  have hH := (c85_stopped_cd_matrix_tendsto_one stop q n S χ ℓ HS hK hMid hU).2
  exact c108_raw_limits_from_stopped_matrix stop q n S χ ℓ F hH

end
end Nuttall.DeficitII
