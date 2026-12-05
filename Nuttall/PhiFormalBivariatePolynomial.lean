import Nuttall.PhiFormalBivariateGaussianCoeff

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

noncomputable section

/-- Multiplication by a single monomial shifts the two coefficient
indices, with exact zero when either coordinate is too small. -/
theorem phiFormal_coeff_monomial_shift (F : MvPowerSeries (Fin 2) ℝ)
    (a : ℝ) (i j k l : ℕ) :
    MvPowerSeries.coeff (phiFormalExponentPair i j)
      (MvPowerSeries.monomial (phiFormalExponentPair k l) a*F) =
      if k ≤ i ∧ l ≤ j then a*MvPowerSeries.coeff (phiFormalExponentPair (i-k) (j-l)) F else 0 := by
  have H : phiFormalExponentPair k l ≤ phiFormalExponentPair i j ↔ k ≤ i ∧ l ≤ j := by
    constructor
    · intro h
      rw [Finsupp.le_def] at h
      exact ⟨by simpa only [phiFormalExponentPair_zero] using h 0,
        by simpa only [phiFormalExponentPair_one] using h 1⟩
    · rintro ⟨hk,hl⟩
      rw [Finsupp.le_def]
      intro t
      have T₀ : phiFormalExponentPair k l 0 ≤ phiFormalExponentPair i j 0 := by simpa using hk
      have T₁ : phiFormalExponentPair k l 1 ≤ phiFormalExponentPair i j 1 := by simpa using hl
      fin_cases t
      · exact T₀
      · exact T₁
  have E : phiFormalExponentPair i j - phiFormalExponentPair k l =
      phiFormalExponentPair (i-k) (j-l) := by
    have E₀ : (phiFormalExponentPair i j - phiFormalExponentPair k l) 0 =
        phiFormalExponentPair (i-k) (j-l) 0 := by simp [Finsupp.tsub_apply]
    have E₁ : (phiFormalExponentPair i j - phiFormalExponentPair k l) 1 =
        phiFormalExponentPair (i-k) (j-l) 1 := by simp [Finsupp.tsub_apply]
    ext t
    fin_cases t
    · exact E₀
    · exact E₁
  rw [MvPowerSeries.coeff_monomial_mul]
  simp only [H,E]

/-- The four terms of the prefactor act by the four expected shifts
on any generating series. -/
theorem phiFormal_coeff_prefactor (F : MvPowerSeries (Fin 2) ℝ) (x : ℝ) (i j : ℕ) :
    let a := fun i j => MvPowerSeries.coeff (phiFormalExponentPair i j) F
    MvPowerSeries.coeff (phiFormalExponentPair i j)
      ((MvPowerSeries.C (2*x)*(1+MvPowerSeries.X 0)*(1+MvPowerSeries.X 1) -
        MvPowerSeries.C 3)*F) =
      (2*x-3)*a i j + 2*x *
        ((if i=0 then 0 else a (i-1) j) +
         (if j=0 then 0 else a i (j-1)) +
         (if i=0 ∨ j=0 then 0 else a (i-1) (j-1))) := by
  intro a
  let U : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0
  let V : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 1
  have hU : U = MvPowerSeries.monomial (phiFormalExponentPair 1 0) 1 := by
    rw [show U = MvPowerSeries.X 0 from rfl,MvPowerSeries.X_def]
    simp [phiFormalExponentPair]
  have hV : V = MvPowerSeries.monomial (phiFormalExponentPair 0 1) 1 := by
    rw [show V = MvPowerSeries.X 1 from rfl,MvPowerSeries.X_def]
    simp [phiFormalExponentPair]
  have hUV : U*V = MvPowerSeries.monomial (phiFormalExponentPair 1 1) 1 := by
    rw [hU,hV,MvPowerSeries.monomial_mul_monomial,mul_one]
    have K : phiFormalExponentPair 1 0 + phiFormalExponentPair 0 1 = phiFormalExponentPair 1 1 := by
      have z : ((phiFormalExponentPair 1 0 + phiFormalExponentPair 0 1) 0) =
          phiFormalExponentPair 1 1 0 := by simp
      have o : ((phiFormalExponentPair 1 0 + phiFormalExponentPair 0 1) 1) =
          phiFormalExponentPair 1 1 1 := by simp
      ext k
      fin_cases k
      · exact z
      · exact o
    rw [K]
  have E :
      (MvPowerSeries.C (2*x)*(1+U)*(1+V) - MvPowerSeries.C 3)*F =
      (MvPowerSeries.C (2*x-3))*F +
        MvPowerSeries.C (2*x)*(U*F + V*F + (U*V)*F) := by
    rw [map_sub]
    ring
  change MvPowerSeries.coeff (phiFormalExponentPair i j) _ = _
  rw [E,hUV,hU,hV]
  simp only [map_add, MvPowerSeries.coeff_C_mul,phiFormal_coeff_monomial_shift,
    zero_le,true_and,and_true,one_mul,Nat.sub_zero]
  dsimp only [a]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [hi,hj,Nat.one_le_iff_ne_zero]

#print axioms phiFormal_coeff_prefactor

end
end Nuttall
