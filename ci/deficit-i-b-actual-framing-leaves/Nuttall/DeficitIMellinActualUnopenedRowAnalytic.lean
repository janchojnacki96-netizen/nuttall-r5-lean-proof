import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalY2OffSourceHolomorphic
import Mathlib.Analysis.Analytic.Polynomial

namespace Nuttall.DeficitI
open Complex Set MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open LowerEndpointGraph PhysicalPhaseAdapter OuterLog
open scoped Topology
noncomputable section

/-- The unopened physical row needs only the analytic normalization
exponential and the same Y. In particular there is no Mellin
clearance condition at the *evaluation* point on the outer face.
The source must still satisfy its actual Mellin clearance. -/
theorem actual_mellin_unopened_row_entry_analyticAt_off_source
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    (hb : 0<b)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let E := fun z => Complex.exp ((q:ℂ)*(G z-ell/2))
    128≤d*a → AnalyticAt ℂ E w →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => physicalMellinLensRow none q p a b u h R lam d ε χ c ell z j) w := by
  intro ε d G E ha hE hg j
  let Y := physicalHomogeneousY c a b χ q τ d
  have hY₁ : AnalyticAt ℂ (fun z => Y z 0) w := by
    simp only [Y,physicalHomogeneousY_first]
    exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) (kernelPolynomial c)) w (mem_univ _)
  have hYd : DifferentiableOn ℂ (fun z => Y z 1) (range (physicalMomentPoint a b χ))ᶜ :=
    fun z hz => (physicalY2_hasDerivAt_off_actual_source c hb hχ hEnds hz hg).differentiableAt.differentiableWithinAt
  have hY₂ : AnalyticAt ℂ (fun z => Y z 1) w :=
    hYd.analyticOnNhd (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl w hSource
  let row := fun z => ![Y z 0*(E z)⁻¹,Y z 1*E z]
  have hrow (z : ℂ) :
      physicalMellinLensRow none q p a b u h R lam d ε χ c ell z=row z := by
    have E₀ := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c
      hRight ha none ell z
    rw [show physicalMellinLensRow none q p a b u h R lam d ε χ c ell z = _ from E₀]
    ext i
    rcases Fin.eq_zero_or_eq_succ i with h0|⟨k,h1⟩
    · subst i
      change physicalYUSRow none q ell (G z) (Complex.exp (weightLog d z))
        (phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) (Y z 0) (Y z 1) (0 : Fin 2) =
        Y z 0*(E z)⁻¹
      simpa only [row,E,physicalSLensCoefficient,mul_zero,add_zero,Complex.exp_neg] using
        (physicalYUSRow_entries none q ell (G z) (Complex.exp (weightLog d z))
          (phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) (Y z 0) (Y z 1)).1
    · have hk : k=0 := Subsingleton.elim _ _
      subst k
      subst i
      exact (physicalYUSRow_entries none q ell (G z) (Complex.exp (weightLog d z))
        (phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) (Y z 0) (Y z 1)).2
  have hr : AnalyticAt ℂ (fun z => row z j) w := by
    fin_cases j
    · exact hY₁.mul (hE.inv (Complex.exp_ne_zero _))
    · exact hY₂.mul hE
  exact hr.congr (Filter.Eventually.of_forall (fun z => congrArg (fun r => r j) (hrow z).symm))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_unopened_row_entry_analyticAt_off_source
