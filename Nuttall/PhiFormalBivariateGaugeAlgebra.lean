import Nuttall.PhiFormalBivariateGaussianCoeff

namespace Nuttall

open scoped PowerSeries
open PowerSeries

noncomputable section

/-- After the two exponential coordinates have been identified with
1+u and 1+v, the two log-gauges cancel their terms in the exponent. -/
theorem phiFormal_bivariate_gauge_cancel
    (X₀ q : ℝ) (u v l r : MvPowerSeries (Fin 2) ℝ)
    (hu : u.constantCoeff = 0) (hv : v.constantCoeff = 0)
    (hl : l.constantCoeff = 0) (hr : r.constantCoeff = 0) :
    let E (g : MvPowerSeries (Fin 2) ℝ) := (PowerSeries.exp ℝ).subst g
    E (MvPowerSeries.C X₀*u-MvPowerSeries.C (5:ℝ)*l) *
      E (MvPowerSeries.C X₀*v-MvPowerSeries.C (5:ℝ)*r) *
      E (MvPowerSeries.C (5:ℝ)*(l+r) -
        MvPowerSeries.C (q*X₀)*((1+u)*(1+v)-1)) =
    E (MvPowerSeries.C (-(q-1)*X₀)*u +
      MvPowerSeries.C (-(q-1)*X₀)*v + MvPowerSeries.C (-q*X₀)*(u*v)) := by
  intro E
  let A := MvPowerSeries.C X₀*u-MvPowerSeries.C (5:ℝ)*l
  let B := MvPowerSeries.C X₀*v-MvPowerSeries.C (5:ℝ)*r
  let C₀ := MvPowerSeries.C (5:ℝ)*(l+r) -
    MvPowerSeries.C (q*X₀)*((1+u)*(1+v)-1)
  have ha : A.constantCoeff = 0 := by simp [A,hu,hl]
  have hb : B.constantCoeff = 0 := by simp [B,hv,hr]
  have hc : C₀.constantCoeff = 0 := by simp [C₀,hu,hv,hl,hr]
  have hab : (A+B).constantCoeff = 0 := by rw [map_add,ha,hb,add_zero]
  have H₁ : E A*E B = E (A+B) := (phiFormalExp_add_mv A B ha hb).symm
  have H₂ : E (A+B)*E C₀ = E (A+B+C₀) := (phiFormalExp_add_mv (A+B) C₀ hab hc).symm
  change E A*E B*E C₀ = _
  rw [H₁,H₂]
  congr 1
  have hlin : (MvPowerSeries.C X₀ : MvPowerSeries (Fin 2) ℝ) - MvPowerSeries.C (q*X₀) =
      MvPowerSeries.C (-(q-1)*X₀) := by
    rw [← map_sub]
    congr 1
    ring
  have hbil : -(MvPowerSeries.C (q*X₀) : MvPowerSeries (Fin 2) ℝ) =
      MvPowerSeries.C (-q*X₀) := by
    rw [← map_neg,neg_mul]
  rw [← hlin,← hbil]
  dsimp [A,B,C₀]
  ring

#print axioms phiFormal_bivariate_gauge_cancel

end
end Nuttall
