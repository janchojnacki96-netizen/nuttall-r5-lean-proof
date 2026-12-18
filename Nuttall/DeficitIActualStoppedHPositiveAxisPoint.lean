import Nuttall.DeficitIActualD7UpperPositiveAxisAnalyticUnit

namespace Nuttall.DeficitI
open Complex Set Filter LensCommonCollar
open CurvedRoot LowerEndpointGraph Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

/-- At either actual positive model axis the same physical stopped H
is analytic. On the lower disk only P is reflected. The fixed raw
S row remains the one with the original physical coef and level. -/
theorem actual_stopped_H_positive_axis_analytic_of_actual_P
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (tip : Bool) {w : ℂ}
    (hF : ContinuousAt (F tip) w) (hModelRe : 0<(F tip w).re)
    (hIn : ‖w-(E tip).chart.tip‖<(E tip).ρ)
    (hOther : (E (!tip)).ρ<‖w-(E (!tip)).chart.tip‖)
    (hS : ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow none n p a b u h R lam d ε χ c ell z j) w) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let v := if tip then w else conj w
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => PU z i j) v) → IsUnit (PU v) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro φ PU v hP hU j
  have hSlit : F tip w∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hModelRe)
  have hArg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hModelRe))
  have hA : (F tip w).arg < 2*Real.pi/3 := by linarith only [hArg.2,Real.pi_pos]
  have hB : -(2*Real.pi/3) < (F tip w).arg := by linarith only [hArg.1,Real.pi_pos]
  have hReg : endpointCircleLensRegion tip (F tip w)=none := by
    simp only [endpointCircleLensRegion,if_neg (not_lt_of_ge hA.le),if_neg (not_lt_of_ge hB.le)]
  have hS' : ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow (endpointCircleLensRegion tip (F tip w))
        n p a b u h R lam d ε χ c ell z j) w := by simpa only [hReg] using hS
  cases tip
  · exact actualStoppedH_lower_entry_analyticAt_of_reflected_P
      E Q F n p a b u h R lam d ε ρ χ c ell hF hSlit hA.ne hB.ne' hIn hOther hS' j hP hU
  · exact actualStoppedH_upper_entry_analyticAt_of_actual_P
      E Q F n p a b u h R lam d ε ρ χ c ell hF hSlit hA.ne hB.ne' hIn hOther hS' j hP hU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_positive_axis_analytic_of_actual_P
