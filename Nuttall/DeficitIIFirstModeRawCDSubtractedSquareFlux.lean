import Nuttall.DeficitIIFirstModeGrowingSquareDecay
import Nuttall.DeficitIIFirstModeRawCDPhysicalInfinity

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open scoped Topology Interval Matrix
noncomputable section

/-- Subtract the actual constant of normalization only from the
evaluated row. Its exterior limit gives a vanishing square flux;
no assertion about the boundary traces or jumps is needed here. -/
theorem c112_raw_subtracted_square_flux_of_limit
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → D8Row) (V : D8Row)
    (pole : ℂ) (j : Fin 2)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hLim : Tendsto H (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ)) (𝓝 V)) :
    let k := fun z : ℂ => ((H z).ofLp j-V.ofLp j)/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 (0:ℂ)) := by
  intro k outer
  apply firstMode_outer_square_flux_tendsto_zero_of_small
    (fun z => (H z).ofLp j-V.ofLp j) pole HK hEnds
  intro B hB
  have hc := ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℂ) j).continuousAt.tendsto).comp hLim
  have hC : ∀ᶠ z : ℂ in cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ),
      ‖(H z).ofLp j-V.ofLp j‖ < B := by
    simpa only [Metric.mem_ball,dist_eq_norm,Function.comp_def] using
      hc.eventually (Metric.ball_mem_nhds (V.ofLp j) hB)
  exact Filter.eventually_inf_principal.mp (hC.mono fun _ h => h.le)

set_option maxHeartbeats 2300000 in
/-- The canonical C109 physical raw rows meet B184's outer-flux
obligation after subtracting their canonical constants. The monic
matrix limit and physical cut hypotheses remain explicit. -/
theorem c112_canonical_raw_cd_subtracted_square_flux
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
    (pole : ℂ) (i j : Fin 2) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    let V : D8Row :=
      WithLp.toLp 2 (fun j => l⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
    let k := fun z : ℂ => ((raw z).ofLp j-V.ofLp j)/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 (0:ℂ)) := by
  intro lam ell l raw V k outer
  have hl := (c109_raw_cd_physical_infinity stop q n S χ ℓ HS
    (fun z hz => (HK.pointwise z hz).2.2) hMid hU).1 i
  exact c112_raw_subtracted_square_flux_of_limit raw V pole j HK hEnds hl

end
end Nuttall.DeficitII
