import Nuttall.PhiFormalExpMonomial
import Nuttall.PhiFormalBivariateDiagonalProduct

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

noncomputable section

def phiFormalExpAxis (b : ℝ) (i : Fin 2) : MvPowerSeries (Fin 2) ℝ :=
  (PowerSeries.exp ℝ).subst (MvPowerSeries.monomial (Finsupp.single i 1) b)

theorem phiFormalExpAxis_eq (b : ℝ) (i : Fin 2) :
    phiFormalExpAxis b i =
      (PowerSeries.exp ℝ).subst (MvPowerSeries.C b*MvPowerSeries.X i : MvPowerSeries (Fin 2) ℝ) := by
  rw [phiFormalExpAxis, MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply b,
    MvPowerSeries.monomial_mul_monomial,zero_add,mul_one]

theorem phiFormalExpAxis_coeff (b : ℝ) (i : Fin 2) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i k) (phiFormalExpAxis b i) =
      b^k/(k.factorial:ℝ) := by
  have E : k • Finsupp.single i 1 = Finsupp.single i k := by
    ext z
    by_cases h : z=i
    · subst z; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h),h]
  rw [← E,phiFormalExpAxis,phiFormalExp_monomial_coeff]
  exact Finsupp.single_ne_zero.mpr (by decide)

theorem phiFormalExpAxis_coeff_off_axis (b : ℝ) (i j : Fin 2) (hji : j ≠ i)
    (e : Fin 2 →₀ ℕ) (he : e j ≠ 0) :
    MvPowerSeries.coeff e (phiFormalExpAxis b i) = 0 := by
  rw [phiFormalExpAxis]
  apply phiFormalExp_monomial_coeff_off_ray _ _ (Finsupp.single_ne_zero.mpr (by decide))
  intro k H
  apply he
  rw [H]
  simp [Finsupp.single_eq_of_ne hji.symm,hji]

/-- Product of independent linear exponentials gives independent Taylor factors. -/
theorem phiFormalExpAxis_pair_coeff (b : ℝ) (i j : ℕ) :
    MvPowerSeries.coeff (phiFormalExponentPair i j)
      (phiFormalExpAxis b 0*phiFormalExpAxis b 1) =
      (b^i/(i.factorial:ℝ))*(b^j/(j.factorial:ℝ)) := by
  rw [MvPowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (Finsupp.single (0:Fin 2) i,Finsupp.single 1 j)]
  · rw [phiFormalExpAxis_coeff,phiFormalExpAxis_coeff]
  · intro w hw hne
    have H := Finset.mem_antidiagonal.mp hw
    by_cases h₁ : w.1 1 = 0
    · by_cases h₂ : w.2 0 = 0
      · exfalso
        apply hne
        have hI := congrArg (fun z : Fin 2 →₀ ℕ => z 0) H
        have hJ := congrArg (fun z : Fin 2 →₀ ℕ => z 1) H
        simp only [Finsupp.add_apply,h₁,h₂,add_zero,zero_add,
          phiFormalExponentPair_zero,phiFormalExponentPair_one] at hI hJ
        apply Prod.ext
        · rw [← phiFormalExponentPair_eta w.1,hI,h₁]
          simp [phiFormalExponentPair]
        · rw [← phiFormalExponentPair_eta w.2,h₂,hJ]
          simp [phiFormalExponentPair]
      · rw [phiFormalExpAxis_coeff_off_axis b 1 0 (by decide) _ h₂,mul_zero]
    · rw [phiFormalExpAxis_coeff_off_axis b 0 1 (by decide) _ h₁,zero_mul]
  · intro hw
    exact (hw (Finset.mem_antidiagonal.mpr rfl)).elim

#print axioms phiFormalExpAxis_pair_coeff

end
end Nuttall
