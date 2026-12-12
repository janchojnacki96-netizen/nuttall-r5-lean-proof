import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot CurvedQuarterRoot OuterLog OuterModel SzegoInfinity SzegoRegularizedTrace
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter LocalGDerivative Airy Airy.Saddle
open LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2400000 in
theorem actualD7UpperCircleValue_eq_regular_outgoing_formula
    {q : ℕ} (hq : 0 < q)
    {a b u h R lam ρ r s dlo dhi K ε d : ℝ} {χ : ℝ → ℝ} {Lchart : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart r s dlo dhi K)
    (F : ℂ → ℂ) {w : ℂ} :
    let chart := fun z => Lchart (z-cartPoint a b)
    let ζ := fun l : ℂ => (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    let f := fun z => Complex.exp (weightLog d z)
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (weightLog d (D.Z l)/2),
      Complex.exp (-(weightLog d (D.Z l)/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(weightLog d (D.Z l)/2)),
      Complex.exp (weightLog d (D.Z l)/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ (deriv χ) (weightLog d))
      (curvedGamma a b χ (D.Z l)) (szegoFunction a b χ (deriv χ) (weightLog d) (D.Z l))
    let P₀ := fun l => N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*
      physicalAiryMatrix (ζ l) .lowerRight*d7RightInverse (ζ l) (ζ l).arg*Fminus l
    let Cexit := fun l => d7ExitCoefficient (f (D.Z l)) (φ (D.Z l)) (q:ℝ)
    F w=chart w → D.Z (chart w)=w → 0<(chart w).re → (chart w).im < 0 →
    (physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) w ↔ w.re<a) →
    actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) F φ w =
      d7ShiftExit (decide (w.re<a)) (P₀ (chart w)) (Cexit (chart w)) := by
  classical
  intro chart ζ f φ Fplus Fminus N P₀ Cexit hF hBack hRe hIm hWedge
  have hArgRange := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe))
  have hNotL : ¬ (chart w).arg < -(2*Real.pi/3) := by
    linarith only [hArgRange.1,Real.pi_pos]
  have hArgN : (chart w).arg < 0 := Complex.arg_neg_iff.mpr hIm
  have hSector : d7CircleTableSector (chart w).arg = .lowerRight := by
    simp only [d7CircleTableSector,if_neg hNotL,if_pos hArgN]
  have hArgZ : (ζ (chart w)).arg=(chart w).arg :=
    Complex.arg_real_mul _ (Real.rpow_pos_of_pos (by exact_mod_cast hq) _)
  change d7ShiftExit (decide (physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) w))
    (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) w) (actualD7HalfWeightUnit d w)
      (d7CircleTableSector (F w).arg) (ζ (F w)) (F w).arg)
    (d7ExitCoefficient (f w) (φ w) (q:ℝ)) = _
  have hd : decide (physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) w) =
      decide (w.re<a) := by
    by_cases hw : w.re<a
    · simp [hWedge.mpr hw, hw]
    · simp [show ¬physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) w
        from fun hp => hw (hWedge.mp hp), hw]
  have hBase : d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) w)
      (actualD7HalfWeightUnit d w) .lowerRight (ζ (chart w)) (chart w).arg = P₀ (chart w) := by
    rw [←hArgZ]
    simpa only [P₀,N,Fplus,Fminus,hBack] using
      (actualD7PhysicalParametrix_value a b d χ (deriv χ) w (ζ (chart w)) .lowerRight)
  rw [hd,hF,hSector,hBase]
  simp only [Cexit,hBack]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_eq_regular_outgoing_formula
