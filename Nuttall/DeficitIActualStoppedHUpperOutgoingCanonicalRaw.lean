import Nuttall.DeficitIPhysicalUpperDiskLensExterior
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalUpperVerticalGSum

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot OuterLog OuterModel SzegoInfinity SzegoRegularizedTrace
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter LocalGDerivative Airy Airy.Saddle
open LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Literal upper stopped H, on the strict lower-right model sector,
is exactly the replicated raw matrix of the checked original
outgoing vertical seam. Only the real geometric side/wedge
identification is consumed. N, half-weight, row and level are the
true physical factors on both sides. -/
theorem actual_stopped_H_upper_outgoing_eq_canonical_raw
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (coef : Fin p → ℂ)
    {a b u h R lam ρ r s dlo dhi K : ℝ} {χ : ℝ → ℝ} {Lchart : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) {w : ℂ} :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let chart := fun z => Lchart (z-cartPoint a b)
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let f := fun z => Complex.exp (weightLog d z)
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (weightLog d (D.Z l)/2),
      Complex.exp (-(weightLog d (D.Z l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(weightLog d (D.Z l)/2)),
      Complex.exp (weightLog d (D.Z l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (D.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (D.Z l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Cexit := fun l => d7ExitCoefficient (f (D.Z l)) (φ (D.Z l)) (q:ℝ)
    let Y := physicalHomogeneousY coef a b χ q τ d
    let S := fun z : ℂ =>
      Matrix.replicateRow (Fin 1) (physicalYUSRow (physicalUpperDiskLensRegion (chart z))
        q ell (G z) (f z) (φ z) (Y z 0) (Y z 1))
    128≤d*a →
    ‖w-(E true).chart.tip‖ < (E true).ρ →
    (E false).ρ ≤ ‖w-(E false).chart.tip‖ →
    F true w=chart w → D.Z (chart w)=w → 0<(chart w).re →
    (chart w).im < 0 →
    (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) w ↔ w.re<a) →
    Matrix.replicateRow (Fin 1) (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell w).ofLp =
      S w*(d7ShiftExit (decide (w.re<a)) (P₀ (chart w)) (Cexit (chart w)))⁻¹ := by
  classical
  intro ε d ell chart ζ f φ G Fplus Fminus N P₀ Cexit Y S
    hCut hIn hOut hF hBack hRe hIm hWedge
  have hArgRange := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe))
  have hNotL : ¬ (chart w).arg < -(2*Real.pi/3) := by
    linarith only [hArgRange.1,Real.pi_pos]
  have hNotU : ¬ 2*Real.pi/3 < (chart w).arg := by
    linarith only [hArgRange.2,Real.pi_pos]
  have hArgN : (chart w).arg < 0 := Complex.arg_neg_iff.mpr hIm
  have hRegion : endpointCircleLensRegion true (chart w)=none := by
    simp only [endpointCircleLensRegion,if_neg hNotU,if_neg hNotL]
  have hSector : d7CircleTableSector (chart w).arg = .lowerRight := by
    simp only [d7CircleTableSector,if_neg hNotL,if_pos hArgN]
  have hArgZ : (ζ (chart w)).arg=(chart w).arg :=
    Complex.arg_real_mul _ (Real.rpow_pos_of_pos (by exact_mod_cast hq) _)
  have hSq : actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ w =
      d7ShiftExit (decide (w.re<a)) (P₀ (chart w)) (Cexit (chart w)) := by
    change d7ShiftExit (decide (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) w))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) w) (actualD7HalfWeightUnit d w)
        (d7CircleTableSector (F true w).arg) (ζ (F true w)) (F true w).arg)
      (d7ExitCoefficient (f w) (φ w) (q:ℝ)) = _
    have hd : decide (physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) w) =
        decide (w.re<a) := by
      by_cases hw : w.re<a
      · simp [hWedge.mpr hw, hw]
      · simp [show ¬physicalSameRadiusExitWedge (F true) (cartPoint a b) I 1 (2*ρ) w
          from fun hp => hw (hWedge.mp hp), hw]
    have hBase : d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) w)
        (actualD7HalfWeightUnit d w) .lowerRight (ζ (chart w)) (chart w).arg = P₀ (chart w) := by
      rw [←hArgZ]
      simpa only [P₀,N,Fplus,Fminus,hBack] using
        (actualD7PhysicalParametrix_value a b d χ (deriv χ) w (ζ (chart w)) .lowerRight)
    rw [hd,hF,hSector,hBase]
    simp only [Cexit,hBack]
  have hS := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam)
    hq τ hX coef hRight hCut none ell w
  have hTag := physicalUpperDiskLensRegion_eq_none_of_re_pos hRe
  rw [d8ActualStoppedH_inside E Q F q p a b u h R lam d ε ρ χ coef ell true hIn hOut]
  simp only [if_true,hF,hRegion,WithLp.ofLp_toLp]
  change Matrix.replicateRow (Fin 1)
      ((physicalMellinLensRow none q p a b u h R lam d ε χ coef ell w) ᵥ*
        (actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true) φ w)⁻¹) = _
  rw [hSq,hS]
  dsimp only [S]
  rw [hTag]
  ext i j
  simp [Matrix.replicateRow,Matrix.vecMul,Matrix.mul_apply,dotProduct,G,f,φ,Y,ε,d] <;> rfl

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_outgoing_eq_canonical_raw
