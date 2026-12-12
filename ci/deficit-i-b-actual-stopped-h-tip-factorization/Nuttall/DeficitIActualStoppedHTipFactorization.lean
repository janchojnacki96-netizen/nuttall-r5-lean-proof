import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalTipHActual
import Nuttall.DeficitIMellinActualLensRowIdentity

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog OuterModel OuterReflection SzegoRegularizedTrace SzegoInfinity
open PhysicalPhaseAdapter LowerEndpointGraph Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3000000 in
/-- At either genuine physical tip the literal stopped H has exactly
the older factorization used for the half-power bound: same Y,
coefficient, normalization, half-weights, true upper exit decision,
and lower reflection. No sectorwise bounds are asserted here. -/
theorem actual_stopped_H_inside_eq_tip_factorization
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ) {a b u h R lam ρ : ℝ} {χ : ℝ→ℝ} (ell : ℂ)
    (hRight : ∀ s∈Ioo (-b) b, a≤χ s) (tip inside : Bool) {w : ℂ}
    (hIn : ‖w-(E tip).chart.tip‖<(E tip).ρ)
    (hOther : (E (!tip)).ρ≤‖w-(E (!tip)).chart.tip‖) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let wM := if tip then w else conj w
    let l := F true wM
    let θ := l.arg
    let z := (Real.rpow (q:ℝ) (2/3:ℝ) : ℂ)*l
    let sector := d7CircleTableSector θ
    let dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
    let D := szegoFunction a b χ (deriv χ) (weightLog d) wM
    let N := physicalTipOuterUnit dinf (curvedGamma a b χ wM) D
      (szegoInfinity_ne_zero a b χ (deriv χ) (weightLog d))
      (curvedGamma_ne_zero a b χ wM) (Complex.exp_ne_zero _)
    let W := physicalTipHalfWeightUnit d wM
    let φ := fun x => LowerEndpointGraph.phaseWithRoot a u h R lam ε x (curvedRoot a b χ x)
    let P := d7ShiftExit inside (d7PhysicalParametrix N W sector z θ)
      (d7ExitCoefficient (Complex.exp (weightLog d wM)) (φ wM) (q:ℝ))
    let region := endpointCircleLensRegion tip (F tip w)
    let Y := physicalHomogeneousY coef a b χ q τ d w
    let G := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
    let S := physicalYUSRow region q ell G (Complex.exp (weightLog d w)) (φ w) (Y 0) (Y 1)
    128≤d*a →
    (inside=true ↔ physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) wM) →
    (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell w).ofLp =
      S ᵥ* (if tip then P else d7Reflection false P)⁻¹ := by
  classical
  intro ε d wM l θ z sector dinf D N W φ P region Y G S hClear hExit
  have hN : actualD7OuterUnit a b d χ (deriv χ) wM=N := rfl
  have hF : actualD7HalfWeightUnit d wM=W := by
    apply Units.ext
    change d7Weight (Complex.exp (weightLog d wM/2)) =
      JumpAlgebra.gaugeInv (Complex.exp (weightLog d wM/2))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d7Weight,JumpAlgebra.gaugeInv]
  have hDec : decide (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) wM)=inside := by
    cases inside
    · have hn : ¬ physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) wM :=
        fun he => by simpa only [Bool.false_eq_true] using hExit.mpr he
      simp [hn]
    · have hp := hExit.mp rfl
      simp [hp]
  have hPU : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ wM=P := by
    unfold actualD7UpperCircleValue
    change d7ShiftExit (decide (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) wM))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) wM) (actualD7HalfWeightUnit d wM)
        sector z θ) (d7ExitCoefficient (Complex.exp (weightLog d wM)) (φ wM) (q:ℝ))=P
    rw [hDec,hN,hF]
  have hS : physicalMellinLensRow region q p a b u h R lam d ε χ coef ell w=S :=
    actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX coef hRight hClear region ell w
  rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ coef ell tip hIn hOther]
  change physicalMellinLensRow region q p a b u h R lam d ε χ coef ell w ᵥ* _ = _
  rw [hS]
  cases tip
  · have hPU' : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ (conj w)=P := hPU
    simp only [Bool.false_eq_true,if_false,lowerParametrixReflection,
      d7Reflection,d7ReflectionGauge,one_mul,mul_one,d7EntryConj]
    change S ᵥ* (Matrix.map (actualD7UpperCircleValue (q:ℝ) ρ a b d χ
      (deriv χ) (F true) φ (conj w)) conj)⁻¹ = S ᵥ* (Matrix.map P conj)⁻¹
    rw [hPU']
  · have hPU' : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ w=P := hPU
    simp only [ite_true]
    change S ᵥ* (actualD7UpperCircleValue (q:ℝ) ρ a b d χ
      (deriv χ) (F true) φ w)⁻¹ = S ᵥ* P⁻¹
    rw [hPU']

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_inside_eq_tip_factorization
