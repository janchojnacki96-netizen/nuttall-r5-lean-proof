import Nuttall.PhiFormalBivariateExponential

namespace Nuttall

open scoped PowerSeries
open PowerSeries

private theorem phiExp_subst_twice {τ : Type*}
    (a : Fin 2 → MvPowerSeries τ ℝ) (ha : MvPowerSeries.HasSubst a)
    (f : MvPowerSeries (Fin 2) ℝ) (hf : PowerSeries.HasSubst f) :
    MvPowerSeries.subst a ((PowerSeries.exp ℝ).subst f) =
      (PowerSeries.exp ℝ).subst (MvPowerSeries.subst a f) := by
  exact MvPowerSeries.subst_comp_subst_apply hf.const ha (PowerSeries.exp ℝ)

/-- Exponentials of zero-constant-term commuting formal series multiply
by adding their exponents. This is obtained by substituting the two
series into the already checked free bivariate identity. -/
theorem phiFormalExp_add_mv {τ : Type*} (F G : MvPowerSeries τ ℝ)
    (hF : F.constantCoeff = 0) (hG : G.constantCoeff = 0) :
    (PowerSeries.exp ℝ).subst (F+G) =
      (PowerSeries.exp ℝ).subst F * (PowerSeries.exp ℝ).subst G := by
  let a (i : Fin 2) := if i=0 then F else G
  have ha : MvPowerSeries.HasSubst a := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    by_cases h : i=0 <;> simp [a,h,hF,hG]
  let X₀ := (MvPowerSeries.X (0:Fin 2) : MvPowerSeries (Fin 2) ℝ)
  let X₁ := (MvPowerSeries.X (1:Fin 2) : MvPowerSeries (Fin 2) ℝ)
  have h₀ : MvPowerSeries.subst a X₀ = F := by
    rw [show X₀ = MvPowerSeries.X 0 from rfl, MvPowerSeries.subst_X ha]
    simp [a]
  have h₁ : MvPowerSeries.subst a X₁ = G := by
    rw [show X₁ = MvPowerSeries.X 1 from rfl,MvPowerSeries.subst_X ha]
    simp [a]
  have H := congrArg (MvPowerSeries.subst a) phiFormalExp_free_add
  change MvPowerSeries.subst a ((PowerSeries.exp ℝ).subst (X₀+X₁)) =
    MvPowerSeries.subst a ((PowerSeries.exp ℝ).subst X₀ * (PowerSeries.exp ℝ).subst X₁) at H
  rw [MvPowerSeries.subst_mul ha,phiExp_subst_twice a ha _ (by
      apply PowerSeries.HasSubst.of_constantCoeff_zero
      simp [X₀,X₁]),
    phiExp_subst_twice a ha X₀ (PowerSeries.HasSubst.X 0),
    phiExp_subst_twice a ha X₁ (PowerSeries.HasSubst.X 1),
    MvPowerSeries.subst_add ha,h₀,h₁] at H
  exact H

#print axioms phiFormalExp_add_mv

end Nuttall
