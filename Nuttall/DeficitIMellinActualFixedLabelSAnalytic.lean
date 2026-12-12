import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitI
open Complex Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog
noncomputable section

/-- Literal same-c S is holomorphic on each fixed physical sector
away from the full original Mellin source and the real axis. This
is an interior face receipt, not a circle or normal-limit result.
The real axis may be treated as a separate artificial height slice. -/
theorem actual_mellin_fixed_lensRow_entry_analyticAt_nonreal_off_source
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    (hb : 0<b) (hu : 0<u)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (region : Option Bool) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128≤d*a → 128<d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow region q p a b u h R lam d ε χ c ell z j) w := by
  intro ε d hA hClear hg j
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hCut : w∉curvedCut b χ := by
    intro h
    apply hSource
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl h
  let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
  let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let g := fun z => (q:ℂ)*(G z-ell/2)
  let f := fun z => Complex.exp (weightLog d z)
  let Y := physicalHomogeneousY c a b χ q τ d
  have hG : AnalyticAt ℂ G w ∧ AnalyticAt ℂ φ w :=
    actual_curvedG_and_phase_analytic_nonreal_off_cut hb hu hχ hEnds.1 hEnds.2 hRight hCut hIm
  have hLg : AnalyticAt ℂ g w := analyticAt_const.mul (hG.1.sub analyticAt_const)
  have hWeight : AnalyticAt ℂ (weightLog d) w := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hCont : Continuous (fun z : ℂ => d*z.re) := continuous_const.mul Complex.continuous_re
    filter_upwards [hCont.continuousAt.tendsto.eventually (Ioi_mem_nhds hClear)] with z hz
    exact (weightLog_hasDerivAt hd hz.le).differentiableAt
  have hf : AnalyticAt ℂ f w := hWeight.cexp'
  have hβ : AnalyticAt ℂ (fun z => (f z)⁻¹*Complex.exp (-((q:ℂ)*φ z))) w :=
    (hf.inv (Complex.exp_ne_zero _)).mul ((analyticAt_const.mul hG.2).neg.cexp')
  have hα : AnalyticAt ℂ (fun z => physicalSLensCoefficient region q (f z) (φ z)) w := by
    cases region with
    | none => exact analyticAt_const
    | some side =>
        cases side with
        | false => simpa only [physicalSLensCoefficient] using hβ
        | true =>
            apply hβ.neg.congr
            exact Filter.Eventually.of_forall (fun z => by
              simp only [Pi.neg_apply,physicalSLensCoefficient])
  have hY₁ : AnalyticAt ℂ (fun z => Y z 0) w := by
    simp only [Y,physicalHomogeneousY_first]
    exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (kernelPolynomial c)) w (mem_univ _)
  have hYd : DifferentiableOn ℂ (fun z => Y z 1) (range (physicalMomentPoint a b χ))ᶜ :=
    fun z hz => (physicalY2_hasDerivAt_off_actual_source c hb hχ hEnds hz hg).differentiableAt.differentiableWithinAt
  have hY₂ : AnalyticAt ℂ (fun z => Y z 1) w :=
    hYd.analyticOnNhd (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl w hSource
  have hEq (z : ℂ) := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c
    (fun y hy => (hRight y hy).le) hA region ell z
  suffices HH : AnalyticAt ℂ
      (fun z => physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1) j) w by
    exact HH.congr (Filter.Eventually.of_forall (fun z => congrArg (fun row => row j) (hEq z).symm))
  fin_cases j
  · have he : (fun z => physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1) 0) =
        (fun z => Y z 0*Complex.exp (-(g z))+
          (Y z 1*Complex.exp (g z))*physicalSLensCoefficient region q (f z) (φ z)) :=
      funext fun z => (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).1
    change AnalyticAt ℂ (fun z => physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1) (0 : Fin 2)) w
    rw [he]
    exact (hY₁.mul hLg.neg.cexp').add ((hY₂.mul hLg.cexp').mul hα)
  · have he : (fun z => physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1) 1) =
        (fun z => Y z 1*Complex.exp (g z)) :=
      funext fun z => (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).2
    change AnalyticAt ℂ (fun z => physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1) (1 : Fin 2)) w
    rw [he]
    exact hY₂.mul hLg.cexp'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_fixed_lensRow_entry_analyticAt_nonreal_off_source
