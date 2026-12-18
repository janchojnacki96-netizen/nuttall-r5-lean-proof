import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set MeasureTheory TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix
noncomputable section

/-- Every raw label of the literal stopped evaluator has a continuous
coordinate at the same physical regular lip point. This does not
assign a side label or give an ordinary limit through the lip. -/
theorem actual_stopped_raw_outer_bank_all_labels_continuousAt
    {q p : ℕ} (hq : 0 < q) (c : Fin p→ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam dTube ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (ell : ℂ) {w₀ : ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hCut : w₀∉curvedCut b χ) (hOff : w₀∉range (physicalMomentPoint a b χ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128 ≤ d*a → 128 ≤ d*w₀.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ region : Option Bool, ∀ j : Fin 2, ContinuousAt
      (fun w => (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell region w).ofLp j) w₀ := by
  intro ε d hd hClear hwClear hDensity region j
  have h := actual_mellin_outer_lip_fixed_label_H_continuousAt (R:=R) hq c τ hX ell region
    hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS hd hClear hwClear hDensity
  simpa only [d8ActualMellinLipRawRow,WithLp.ofLp_toLp] using (continuousAt_pi.mp h j)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_raw_outer_bank_all_labels_continuousAt
