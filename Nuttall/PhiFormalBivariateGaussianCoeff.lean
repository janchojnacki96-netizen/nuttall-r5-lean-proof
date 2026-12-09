import Nuttall.PhiFormalExpAxisProduct
import Nuttall.PhiFormalExpAdd

namespace Nuttall

open scoped PowerSeries BigOperators
open PowerSeries Finsupp

noncomputable section

/-- Formal version of exp(bU+bV+cUV). -/
def phiFormalBivariateGaussian (b c : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  (PowerSeries.exp ℝ).subst
    (MvPowerSeries.C b*MvPowerSeries.X 0 + MvPowerSeries.C b*MvPowerSeries.X 1 +
      MvPowerSeries.C c*(MvPowerSeries.X 0*MvPowerSeries.X 1) : MvPowerSeries (Fin 2) ℝ)

theorem phiFormalBivariateGaussian_coeff (b c : ℝ) (i j : ℕ) :
    MvPowerSeries.coeff (phiFormalExponentPair i j) (phiFormalBivariateGaussian b c) =
      ∑ k ∈ Finset.range (min i j+1),
        (b^(i-k)/((i-k).factorial:ℝ))*(b^(j-k)/((j-k).factorial:ℝ))*(c^k/(k.factorial:ℝ)) := by
  let d := phiFormalExponentPair 1 1
  let L : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C b*MvPowerSeries.X 0
  let R : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C b*MvPowerSeries.X 1
  let G := (PowerSeries.exp ℝ).subst (MvPowerSeries.monomial d c)
  have hc : MvPowerSeries.C c*(MvPowerSeries.X 0*MvPowerSeries.X 1) = MvPowerSeries.monomial d c := by
    rw [MvPowerSeries.X_def,MvPowerSeries.X_def,MvPowerSeries.monomial_mul_monomial,
      ← MvPowerSeries.monomial_zero_eq_C_apply c,MvPowerSeries.monomial_mul_monomial,zero_add,mul_one,mul_one]
    rfl
  have hd : d ≠ 0 := by
    intro e
    have H := congrArg (fun z : Fin 2 →₀ ℕ => z 0) e
    simp [d] at H
  have hG (a : Fin 2 →₀ ℕ) (h : a 0 ≠ a 1) : MvPowerSeries.coeff a G = 0 := by
    apply phiFormalExp_monomial_coeff_off_ray _ _ hd _ c
    intro k e
    apply h
    rw [e]
    simp [d,Finsupp.smul_apply]
  have h₀ : L.constantCoeff = 0 := by simp [L]
  have h₁ : R.constantCoeff = 0 := by simp [R]
  have h₂ : (MvPowerSeries.monomial d c).constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,MvPowerSeries.coeff_monomial,if_neg hd.symm]
  unfold phiFormalBivariateGaussian
  rw [hc]
  change MvPowerSeries.coeff _ ((PowerSeries.exp ℝ).subst (L+R+MvPowerSeries.monomial d c)) = _
  rw [phiFormalExp_add_mv _ _ (by simp [h₀,h₁]) h₂,phiFormalExp_add_mv L R h₀ h₁]
  change MvPowerSeries.coeff _ (((PowerSeries.exp ℝ).subst L * (PowerSeries.exp ℝ).subst R)*G) = _
  rw [phiFormal_coeff_mul_diagonal _ _ hG]
  apply Finset.sum_congr rfl
  intro k hk
  have E : k • d = phiFormalExponentPair k k := by
    have Z : (k • d) 0 = k := by simp [d,Finsupp.smul_apply]
    have O : (k • d) 1 = k := by simp [d,Finsupp.smul_apply]
    rw [← phiFormalExponentPair_eta (k • d),Z,O]
  rw [← E]
  have hdg : MvPowerSeries.coeff (k • d) G = c^k/(k.factorial:ℝ) :=
    phiFormalExp_monomial_coeff _ hd _ _
  rw [hdg]
  change _ = _
  simp only [L,R,← phiFormalExpAxis_eq,phiFormalExpAxis_pair_coeff,
    phiFormalExponentPair_zero,phiFormalExponentPair_one]

#print axioms phiFormalBivariateGaussian_coeff

end
end Nuttall
