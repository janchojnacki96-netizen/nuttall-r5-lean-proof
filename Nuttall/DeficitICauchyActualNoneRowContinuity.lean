import Nuttall.DeficitICauchyActualRawNoneExteriorTuple
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Mathlib.Analysis.Analytic.Polynomial

/-! Ordinary continuity of the literal none exterior row, at either
a nonreal admitted point or a real point where the actual selected
sheet stays between zero and one. This is not a new phase branch.
The actual density identity identifies Y₂ before taking the limit. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix

set_option autoImplicit false

/-- The actual selected gauge is analytic at real points as well
when its two literal principal logarithm inputs are positive in
real projection. No assumption on the other root sheet. -/
theorem actual_curvedG_analytic_of_positive_selected_sheet
    {a b u h R lam ε : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    (hb : 0<b) (hχc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y∈Ioo (-b) b, a<χ y) (hOff : w∉curvedCut b χ)
    (hQ : let v := rootSheet a u w (curvedRoot a b χ w); 0<v.re ∧ v.re<1) :
    AnalyticAt ℂ (fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))) w := by
  let T := curvedRoot a b χ
  let v (z : ℂ) := rootSheet a u z (T z)
  have hRoot : AnalyticAt ℂ T w := curvedRoot_holomorphic hb hχc hL hR hχ w hOff
  have hv : AnalyticAt ℂ v w := by unfold v rootSheet; fun_prop
  have hL₀ : AnalyticAt ℂ (fun z => Complex.log (v z)) w :=
    hv.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hQ.1))
  have hV₁ : AnalyticAt ℂ (fun z => 1-v z) w := analyticAt_const.sub hv
  have hP₁ : 0<(1-v w).re := by
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr hQ.2
  have hL₁ : AnalyticAt ℂ (fun z => Complex.log (1-v z)) w :=
    hV₁.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hP₁))
  change AnalyticAt ℂ (fun z => localG u h R lam ε z (v z)) w
  unfold localG
  fun_prop

set_option maxHeartbeats 1400000 in
/-- Both literal exterior coordinates are continuous at the same
physical point and parameters, including real-right event points
covered by the exact positive selected-sheet estimate. -/
theorem d8ActualMellinLipRawRow_none_coordinate_continuousAt
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} {w : ℂ}
    (hu : 0<u) (hρ : 0≤ρ) (c : Fin p→ℂ) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    0<d →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W →
    w∉curvedCut b χ →
    w∉range (physicalMomentPoint a b χ) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (w.im≠0 ∨ (let v := rootSheet a u w (curvedRoot a b χ w); 0<v.re ∧ v.re<1)) →
    ∀ j : Fin 2, ContinuousAt (fun z =>
      (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j) w := by
  intro ε d hd hda HT HS hOff hSrc hInt hSlits
  have hGc : ∀ y∈Ioo (-b) b, a<χ y := fun y hy => (HS.graph.graph_value y hy).1
  let Vsel (z : ℂ) := rootSheet a u z (curvedRoot a b χ z)
  let g (z : ℂ) := localG u h R lam ε z (Vsel z)
  have hG : AnalyticAt ℂ g w := by
    rcases hSlits with hi|hi
    · exact (actual_curvedG_and_phase_analytic_nonreal_off_cut HS.graph.height_pos hu
        HS.graph.graph_cont HS.graph.left_end HS.graph.right_end hGc hOff hi).1
    · exact actual_curvedG_analytic_of_positive_selected_sheet HS.graph.height_pos
        HS.graph.graph_cont HS.graph.left_end HS.graph.right_end hGc hOff hi
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell
  have hE : ContinuousAt E w := by
    change ContinuousAt (fun z => Complex.exp (((q:ℝ):ℂ)*(g z-ell/2))) w
    exact Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hG.continuousAt.sub continuousAt_const))
  have hEne : E w≠0 := Complex.exp_ne_zero _
  have hY₁ : ContinuousAt (fun z => (kernelPolynomial c).eval z) w :=
    ((AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (kernelPolynomial c)) _ (mem_univ _)).continuousAt
  have hY₂raw : ContinuousAt (fun z => physicalHomogeneousY c a b χ q t d z 1) w :=
    (physicalY2_hasDerivAt_off_actual_source c HS.graph.height_pos HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hSrc hInt).continuousAt
  have hY₂eq : (fun z => physicalHomogeneousY c a b χ q t d z 1) =
      physicalMellinY₂ q p a b d ε χ c :=
    funext (actualMellin_rawY₂_eq_physicalY₂ hq t hX c (fun y hy => (hGc y hy).le) hda)
  rw [hY₂eq] at hY₂raw
  let A := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell
  have hA₀ : ContinuousAt (fun z => (A z).1) w :=
    hY₁.div hE hEne
  have hA₁ : ContinuousAt (fun z => (A z).2) w :=
    hY₂raw.mul hE
  let N := physicalMellinOuterModelInv a b d χ
  have hN : ContinuousAt N w := (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT HS hOff).1
  have hNij (i j : Fin 2) : ContinuousAt (fun z => N z i j) w :=
    (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hN)
  have hExt : ContinuousAt (physicalMellinExteriorRow q p a b u h R lam d ε χ c ell) w := by
    change ContinuousAt (fun z =>
      ((A z).1*N z 0 0+(A z).2*N z 1 0,(A z).1*N z 0 1+(A z).2*N z 1 1)) w
    exact ((hA₀.mul (hNij 0 0)).add (hA₁.mul (hNij 1 0))).prodMk
      ((hA₀.mul (hNij 0 1)).add (hA₁.mul (hNij 1 1)))
  let H := fun z => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none z
  have hEqual : (fun z => ((H z).ofLp 0,(H z).ofLp 1)) =
      physicalMellinExteriorRow q p a b u h R lam d ε χ c ell :=
    funext (d8ActualMellinLipRawRow_none_coordinates_eq_exteriorRow q p a b u h R lam d ε χ c ell)
  have hTuple : ContinuousAt (fun z => ((H z).ofLp 0,(H z).ofLp 1)) w := by
    rw [hEqual]
    exact hExt
  intro j
  fin_cases j
  · exact hTuple.fst
  · exact hTuple.snd

end Nuttall.DeficitI
