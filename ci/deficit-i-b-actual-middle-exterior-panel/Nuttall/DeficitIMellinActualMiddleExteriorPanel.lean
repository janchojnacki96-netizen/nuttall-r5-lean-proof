import Nuttall.DeficitIMellinActualUnopenedRowAnalytic
import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.Topology.ExtendFrom

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 900000 in
/-- The neighboring outside panel's literal unopened row is
analytic throughout its closed trimmed domain, including its true
lip bank. No evaluation-point Mellin guard is inserted at a far-left
panel; the Y₂ source itself retains its actual Mellin normalization. -/
theorem actual_mellin_middle_exterior_none_analytic_on_panel
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hb : 0<b) (hρ : 0<ρ)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticOnNhd ℂ (fun z => H z j)
      {z : ℂ | z.im∈Icc α β ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re)} := by
  intro ε d H hdEq hClearA hg j z hz
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have ha : z.im∈Ioo (-b) b := by
    have H := hY hz.1
    exact ⟨by linarith only [H.1,hρ],by linarith only [H.2,hρ]⟩
  have hIm' : z.im≠0 := fun e => hIm (e ▸ hz.1)
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hNe : z.re≠χ z.im := by
    intro e
    rcases hz.2 with h | h <;> rw [e] at h <;> linarith only [h,hρ]
  have hCut : z∉curvedCut b χ := fun e => hNe e.2
  have hOff : z∉range (physicalMomentPoint a b χ) := by
    rw [physicalMomentPoint_range_eq hEnds]
    rintro (h|h)
    · exact hCut h
    · rcases h.2 with e|e
      · exact (not_le_of_gt ha.1) e
      · exact (not_le_of_gt ha.2) e
  have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut (u:=u) (h:=h) (R:=R) (lam:=lam)
    (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hCut hIm').1
  have hE : AnalyticAt ℂ (fun w => Complex.exp ((q:ℂ)*
      (localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))-ell/2))) z :=
    (analyticAt_const.mul (hG.sub analyticAt_const)).cexp
  have hS := actual_mellin_unopened_row_entry_analyticAt_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hb hχ hEnds (fun t ht => (hRight t ht).le)
    hOff ell hClearA hE hg
  have HS' : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have HT' : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ.le HT' HS' hCut
  change AnalyticAt ℂ (fun z => (physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
    ᵥ* physicalMellinOuterModelInv a b d χ z) j) z
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact ((hS 0).mul (hN 0 j)).add ((hS 1).mul (hN 1 j))

/-- Matched horizontal boundary between neighboring ordinary
unopened exterior faces. Because both are the same literal face
branch, no normal-limit exchange is needed on the cut. The only
incidence input is that this very slice is in each face closure;
the closed-band geometry gives this even at genuine corners. -/
theorem actual_mellin_middle_exterior_none_shared_horizontal_flux
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap α β y s t : ℝ} {χ : ℝ→ℝ}
    {U V W Below Above : Set ℂ}
    (hu : 0<u) (hb : 0<b) (hρ : 0<ρ)
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ)) (hIm : (0:ℝ)∉Icc α β)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w : ℂ) (hy : y∈Icc α β)
    (hPanel : ∀ x∈uIcc s t, x≤χ y-ρ ∨ χ y+ρ≤x)
    (hBelow : ∀ x∈uIcc s t, (x:ℂ)+(y:ℂ)*I∈closure Below)
    (hAbove : ∀ x∈uIcc s t, (x:ℂ)+(y:ℂ)*I∈closure Above) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      graphHorizontal (fun z => extendFrom Below (fun u => H u j) z/(z-w)) y s t =
      graphHorizontal (fun z => extendFrom Above (fun u => H u j) z/(z-w)) y s t := by
  intro ε d H hdEq ha hg j
  have hPanelH := actual_mellin_middle_exterior_none_analytic_on_panel
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hu hb hρ hY hIm HT HS ell hdEq ha hg j
  unfold graphHorizontal
  apply intervalIntegral.integral_congr
  intro x hx
  let z := (x:ℂ)+(y:ℂ)*I
  have hzr : z.re=x := by simp [z,Complex.mul_re]
  have hzi : z.im=y := by simp [z,Complex.mul_im]
  have hz : z.im∈Icc α β ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re) := by
    rw [hzr,hzi]
    exact ⟨hy,hPanel x hx⟩
  have HC : ContinuousAt (fun u => H u j) z := (hPanelH z hz).continuousAt
  have E₁ := extendFrom_eq (hBelow x hx) HC.continuousWithinAt
  have E₂ := extendFrom_eq (hAbove x hx) HC.continuousWithinAt
  change extendFrom Below (fun u => H u j) z/(z-w) =
    extendFrom Above (fun u => H u j) z/(z-w)
  rw [E₁,E₂]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_middle_exterior_none_analytic_on_panel
#print axioms Nuttall.DeficitI.actual_mellin_middle_exterior_none_shared_horizontal_flux
