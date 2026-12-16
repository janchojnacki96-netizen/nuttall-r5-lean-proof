import Nuttall.DeficitIIFirstModeOuterSquareOfExteriorLimit
import Nuttall.DeficitIIFirstModeFarStoppedRowContinuity
import Nuttall.DeficitIIFirstModeRawCDPhysicalInfinity

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open scoped Topology Interval Matrix
noncomputable section

set_option maxHeartbeats 2300000 in
/-- Both outer conditions for the actual raw Christoffel–Darboux row.
The normalized matrix limit and density integrability are kept explicit. -/
theorem c120_canonical_raw_outer_square_conditions
    (stop : D10ActualStoppedContour) (q n : ℕ)
    {e Xr L η J G Kmax δ : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) {V W Z : Set ℂ}
    (HS : SzegoLocalTubeData S.a S.b Xr L η J G χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) V W Z)
    (HK : PhysicalCutGeometry S.a δ Kmax (curvedCut S.b χ))
    (hEnds : χ (-S.b)=S.a ∧ χ S.b=S.a)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-S.b) S.b ∧
      ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (e^8) χ bank y-χ y| ≤
        max (stop.Q.c₁/stop.Q.m) 1*e^8)
    (hU : Tendsto (fun w : ℂ => (fun i j => (c81NormalizedCDRow q n S χ ℓ i w).ofLp j :
      Matrix (Fin 2) (Fin 2) ℂ))
      (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint S.a S.b χ))ᶜ)) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (i j : Fin 2)
    (hu : 0 < S.u) (hd : 0 < 4*(q:ℝ)*e)
    (hI : Integrable (firstModeSourceDensity q (n+2) S.a S.b (4*(q:ℝ)*e) e χ (c81CDCoeff ℓ n i)))
    (pole : ℂ) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    let V : D8Row :=
      WithLp.toLp 2 (fun j => l⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
    let k := fun z : ℂ => (raw z).ofLp j/(z-pole)
    Tendsto (c113SquareFlux (fun z => (raw z).ofLp j-V.ofLp j) pole) atTop (𝓝 0) ∧
    (∀ᶠ T : ℝ in atTop,
      IntervalIntegrable (fun x => k (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => k (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint (-T) y)*I) volume (-T) T) := by
  intro lam ell l raw V k
  have hl := (c109_raw_cd_physical_infinity stop q n S χ ℓ HS
    (fun z hz => (HK.pointwise z hz).2.2) hMid hU).1 i
  have hc := ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℂ) j).continuousAt.tendsto).comp hl
  have hfar := firstMode_stopped_far_continuous_off_source (h:=S.h) (R:=S.R) (lam:=lam) (ρ:=e^8) stop HS hu hd
    (c81CDCoeff ℓ n i) ell hI (fun z hz => (HK.pointwise z hz).2.2) hMid j
  exact firstMode_outer_square_conditions_of_exterior_limit
    (fun z => (raw z).ofLp j) (V.ofLp j) pole HK hEnds hfar hc

end
end Nuttall.DeficitII
