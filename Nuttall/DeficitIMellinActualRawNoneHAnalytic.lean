import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitIMellinActualUnopenedRowAnalytic
import Nuttall.DeficitIPhysicalCurvedGOffCut

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance SzegoLocalTubeBound OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open HomogeneousRow LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1600000 in
/-- The actual exterior H germ at an artificial chart cutoff needs
no Mellin real-part clearance: the selector has label none, and the
potentially singular lens shear does not enter this row. -/
theorem actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j) w := by
  intro ε d hdEq ha hg j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hSource
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl H
  have HS' : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have HT' : PhysicalCutTubeClearance a Δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hCut hIm).1
  have hGauge : AnalyticAt ℂ
      (fun z => Complex.exp ((q:ℂ)*
        (localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))-ell/2))) w :=
    (analyticAt_const.mul (hG.sub analyticAt_const)).cexp
  have hS := actual_mellin_unopened_row_entry_analyticAt_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hb hχ hEnds
    (fun y hy => (hRight y hy).le) hSource ell ha hGauge hg
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ HT' HS' hCut
  change AnalyticAt ℂ
    (fun z => (physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z) j) w
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
