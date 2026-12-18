import Nuttall.DeficitIEndpointPositivity
import Nuttall.DeficitIEndpointPhaseFTC

namespace Nuttall.DeficitI.PhysicalPhaseAdapter

open Complex Set MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPhaseFTC
open scoped Interval

noncomputable section

def localG (u h R lam ε : ℝ)
    (w p : ℂ) : ℂ :=
  (((2/R-ε)*u : ℝ):ℂ)*p +
  (2-(ε:ℂ)*w)*Complex.log (1-p) -
  (lam:ℂ)*Complex.log p +
  (lam*Real.log h : ℝ) -
  (ε*h : ℝ)

def liftedSheet (a u : ℝ)
    (A c B₀ s v : ℂ) : ℂ :=
  ((a:ℂ)-(A+v^2) +
    s*v*rootFactor c B₀ (v^2)) /
      (2*(u:ℂ))

def liftedG (a u h R lam ε : ℝ)
    (A c B₀ s v : ℂ) : ℂ :=
  localG u h R lam ε
    (A+v^2)
    (liftedSheet a u A c B₀ s v)

def physicalLocalPhase (a u h R lam ε : ℝ)
    (A c B₀ v : ℂ) : ℂ :=
  liftedG a u h R lam ε A c B₀ 1 v -
  liftedG a u h R lam ε A c B₀ (-1) v

/-- The local phase constant follows from
coincidence of the sheets at the branch point. -/
theorem physicalLocalPhase_zero
    (a u h R lam ε : ℝ) (A c B₀ : ℂ) :
    physicalLocalPhase
      a u h R lam ε A c B₀ 0 = 0 := by
  simp [physicalLocalPhase,
    liftedG, liftedSheet]

def sheetRate (R ε : ℝ) (p : ℂ) : ℂ :=
  ((2/R : ℝ):ℂ)*(p/(1-p)) -
    (ε:ℂ)*Complex.log (1-p)

/-- Exact algebraic reduction of the
difference of the two sheet derivatives. -/
theorem sheetRate_difference
    {u h R ε : ℝ} {p q T w : ℂ}
    (hrat :
      p/(1-p)-q/(1-q) = T/w)
    (hlog :
      Complex.log (1-p)-Complex.log (1-q) =
        -T*(∫ t in (0:ℝ)..1,
          (phaseDenom u h w t)⁻¹)) :
    sheetRate R ε p-sheetRate R ε q =
      T*phaseM u h R ε w := by

  unfold sheetRate

  calc
    _ = ((2/R : ℝ):ℂ)*
          (p/(1-p)-q/(1-q)) -
        (ε:ℂ)*
          (Complex.log (1-p)-
            Complex.log (1-q)) := by ring
    _ = _ := by
      rw [hrat, hlog]
      unfold phaseM
      simp only [div_eq_mul_inv]
      ring

/-- Local interface to the differentiated
G-expressions of the manuscript. -/
theorem physical_phase_deriv_of_sheets
    {a u h R lam ε : ℝ}
    {A c B₀ v : ℂ}
    (hp : HasDerivAt
      (liftedG a u h R lam ε A c B₀ 1)
      (2*v*sheetRate R ε
        (liftedSheet a u A c B₀ 1 v)) v)
    (hm : HasDerivAt
      (liftedG a u h R lam ε A c B₀ (-1))
      (2*v*sheetRate R ε
        (liftedSheet a u A c B₀ (-1) v)) v)
    (hrat :
      let p := liftedSheet a u A c B₀ 1 v
      let q := liftedSheet a u A c B₀ (-1) v
      p/(1-p)-q/(1-q) =
        (v*rootFactor c B₀ (v^2))/(A+v^2))
    (hlog :
      let p := liftedSheet a u A c B₀ 1 v
      let q := liftedSheet a u A c B₀ (-1) v
      Complex.log (1-p)-Complex.log (1-q) =
        -(v*rootFactor c B₀ (v^2))*
          (∫ t in (0:ℝ)..1,
            (phaseDenom u h (A+v^2) t)⁻¹)) :
    HasDerivAt
      (physicalLocalPhase
        a u h R lam ε A c B₀)
      (2*v^2*endpointH c B₀
        (fun ξ => phaseM u h R ε (A+ξ))
        (v^2)) v := by

  let p := liftedSheet a u A c B₀ 1 v
  let q := liftedSheet a u A c B₀ (-1) v

  have H := hp.sub hm

  have hrate :=
    sheetRate_difference
      (R := R) (ε := ε)
      hrat hlog

  have heq :
      2*v*sheetRate R ε p -
        2*v*sheetRate R ε q =
      2*v^2*endpointH c B₀
        (fun ξ => phaseM u h R ε (A+ξ))
        (v^2) := by
    calc
      _ = 2*v*(sheetRate R ε p -
          sheetRate R ε q) := by ring
      _ = _ := by
        rw [hrate]
        unfold endpointH
        ring

  change HasDerivAt
    (physicalLocalPhase
      a u h R lam ε A c B₀)
    (2*v*sheetRate R ε p -
      2*v*sheetRate R ε q) v at H

  rw [heq] at H
  exact H

/-- The physical local G-difference is
identified with the already constructed chart
once its local derivative has been supplied. -/
theorem physicalLocalPhase_eq_radial
    {a u h R lam ε r : ℝ}
    {A c B₀ v : ℂ}
    (hr : 0 < r)
    (hv : v ∈ ball (0:ℂ) r)
    (hder : ∀ z ∈ ball (0:ℂ) r,
      HasDerivAt
        (physicalLocalPhase
          a u h R lam ε A c B₀)
        (2*z^2*endpointH c B₀
          (fun ξ => phaseM u h R ε (A+ξ))
          (z^2)) z)
    (hc : ContinuousOn
      (endpointH c B₀
        (fun ξ => phaseM u h R ε (A+ξ)))
      (ball (0:ℂ) (r^2))) :
    physicalLocalPhase
      a u h R lam ε A c B₀ v =
    liftedPhase
      (endpointH c B₀
        (fun ξ => phaseM u h R ε (A+ξ)))
      v := by

  exact lifted_phase_eq_radial
    hr hv
    (physicalLocalPhase_zero
      a u h R lam ε A c B₀)
    hder hc

#print axioms physicalLocalPhase_zero
#print axioms sheetRate_difference
#print axioms physical_phase_deriv_of_sheets
#print axioms physicalLocalPhase_eq_radial

end

end Nuttall.DeficitI.PhysicalPhaseAdapter

