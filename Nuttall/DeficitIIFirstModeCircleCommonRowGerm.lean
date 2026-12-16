import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitILensActualCircleLocalClassifier
import Nuttall.DeficitIIFirstModePhysicalUpperAiryOnCircle

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open LensCommonCollar TruncatedDeformation SzegoLocalTubeBound
open Airy Airy.Saddle OuterReflection
open scoped Topology Matrix ComplexConjugate
noncomputable section

/-- At a regular physical circle point the selected common lens row
has one ordinary germ. The fixed-label proof keeps the actual moment
coefficients and normalization, including at the lower endpoint. -/
theorem firstMode_circle_selected_lensRow_continuousAt
    {q p : ℕ} {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool) (chart : ℂ → ℂ) {w : ℂ}
    (hoff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hChart : ContinuousAt chart w) (hSlit : chart w ∈ slitPlane)
    (hPos : (chart w).arg ≠ 2*Real.pi/3) (hNeg : (chart w).arg ≠ -(2*Real.pi/3))
    (hDom : w ∈ firstModeLogDomain d) :
    ContinuousAt (fun z =>
      firstModeLensRow (endpointCircleLensRegion tip (chart z)) q p
        a b u h R lam d ε χ c ell z) w := by
  let region := endpointCircleLensRegion tip (chart w)
  let fixed := firstModeLensRow region q p a b u h R lam d ε χ c ell
  have hArg := (Complex.continuousAt_arg hSlit).comp hChart
  have hLabels := endpointCircleLensRegion_eventually_const tip hArg hPos hNeg
  have hFixed : ContinuousAt fixed w := by
    refine continuousAt_pi.2 (fun j => ?_)
    exact (firstMode_fixed_lensRow_analyticAt (h:=h) (R:=R) (lam:=lam)
      HS hd hu c ell region hI hoff hIm (Or.inr hDom) j).continuousAt
  apply hFixed.congr
  filter_upwards [hLabels] with x hx
  change firstModeLensRow region q p a b u h R lam d ε χ c ell x =
    firstModeLensRow (endpointCircleLensRegion tip (chart x)) q p
      a b u h R lam d ε χ c ell x
  rw [hx]

/-- Reflection transports only the Airy matrix, not the lens-row
coefficients, and retains the actual matrix on the lower circle. -/
theorem firstMode_circle_reflected_parametrix_continuousAt_and_unit
    (PU : ℂ → Mat) {w : ℂ}
    (hPU : ContinuousAt PU (conj w)) (hUnit : IsUnit (PU (conj w))) :
    ContinuousAt (lowerParametrixReflection PU) w ∧
      IsUnit (lowerParametrixReflection PU w) := by
  let PL := lowerParametrixReflection PU
  have hMap : Continuous (fun M : Mat => M.map conj) :=
    continuous_id.matrix_map Complex.continuous_conj
  have hPL : ContinuousAt PL w := by
    exact hMap.continuousAt.comp (hPU.comp Complex.continuous_conj.continuousAt)
  refine ⟨hPL,?_⟩
  obtain ⟨PV,hPV⟩ := hUnit
  refine ⟨d7ReflectionUnit false PV,?_⟩
  rw [d7ReflectionUnit_val,hPV]
  simp [PL,lowerParametrixReflection,d7Reflection,d7ReflectionGauge,d7EntryConj]

end
end Nuttall.DeficitII
