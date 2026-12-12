import Nuttall.DeficitILensEndpointCutoff
import Nuttall.DeficitIRealArcsinAnalyticInterior
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitI
open Complex Set
open LensEndpointAngles
noncomputable section

/-- The exact unclamped extension of the physical angular model turn.
It agrees with the actual turn on the full closed parameter interval,
including the two joins, but is not a new exterior model continuation. -/
def analyticLensTurnModel (ρ c₁ C₁ : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  lensPoint t upper (lensBlend ρ c₁ t (cutoffPoly ((t-C₁*ρ)/(C₁*ρ))))

theorem analyticLensTurnModel_eq_actual_on_closed_turn
    {ρ c₁ C₁ t : ℝ} (upper : Bool) (hD : 0 < C₁*ρ)
    (ht : t ∈ Icc (C₁*ρ) (2*(C₁*ρ))) :
    analyticLensTurnModel ρ c₁ C₁ upper t = lensTransition ρ c₁ C₁ upper t := by
  have h₀ : 0 ≤ (t-C₁*ρ)/(C₁*ρ) := div_nonneg (sub_nonneg.mpr ht.1) hD.le
  have h₁ : (t-C₁*ρ)/(C₁*ρ) ≤ 1 := by
    apply (div_le_iff₀ hD).2
    linarith [ht.2]
  unfold analyticLensTurnModel lensTransition lensCutoff unitCutoff
  change _ = lensPoint t upper (lensBlend ρ c₁ t
    (cutoffPoly (max 0 (min 1 ((t-C₁*ρ)/(C₁*ρ))))))
  rw [min_eq_right h₁, max_eq_right h₀]

theorem analyticLensTurnModel_analyticAt
    {ρ c₁ C₁ t : ℝ} (upper : Bool) (hD : C₁*ρ ≠ 0) (ht : t≠0)
    (hArg : c₁*ρ/t ∈ Ioo (-1:ℝ) 1) :
    AnalyticAt ℝ (analyticLensTurnModel ρ c₁ C₁ upper) t := by
  let T : ℝ→ℝ := fun x => cutoffPoly ((x-C₁*ρ)/(C₁*ρ))
  let L : ℝ→ℝ := fun x => lensBlend ρ c₁ x (T x)
  let θ : ℝ→ℝ := fun x => lensAngle upper (L x)
  have hT : AnalyticAt ℝ T t := by
    unfold T cutoffPoly
    fun_prop (disch := exact hD)
  have hArc : AnalyticAt ℝ (fun x : ℝ => Real.arcsin (c₁*ρ/x)) t :=
    (real_arcsin_analyticAt_interior hArg).comp (by fun_prop (disch := exact ht))
  have hL : AnalyticAt ℝ L t := by
    change AnalyticAt ℝ
      (fun x => (1-T x)*(Real.pi/3)+T x*Real.arcsin (c₁*ρ/x)) t
    exact ((analyticAt_const.sub hT).mul analyticAt_const).add (hT.mul hArc)
  have hθ : AnalyticAt ℝ θ t := by
    cases upper
    · change AnalyticAt ℝ (fun x => -(Real.pi-L x)) t
      exact (analyticAt_const.sub hL).neg
    · change AnalyticAt ℝ (fun x => Real.pi-L x) t
      exact analyticAt_const.sub hL
  have hθC : AnalyticAt ℝ (fun x => (θ x:ℂ)) t :=
    (Complex.ofRealCLM.analyticAt (θ t)).comp hθ
  have hExp : AnalyticAt ℝ (fun x => Complex.exp ((θ x:ℂ)*I)) t :=
    (analyticAt_cexp.restrictScalars).comp (hθC.mul analyticAt_const)
  have hOf : AnalyticAt ℝ (fun x : ℝ => (x:ℂ)) t := Complex.ofRealCLM.analyticAt t
  have h := hOf.mul hExp
  convert h using 1
  ext x
  change lensPoint x upper (L x) = (x:ℂ)*Complex.exp ((θ x:ℂ)*I)
  rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
  simp [lensPoint,θ,Complex.mul_re,Complex.mul_im]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.analyticLensTurnModel_eq_actual_on_closed_turn
#print axioms Nuttall.DeficitI.analyticLensTurnModel_analyticAt
