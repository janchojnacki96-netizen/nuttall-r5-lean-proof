import Nuttall.MomentXiComplexSeries
import Mathlib.NumberTheory.LSeries.ZetaZeros

namespace Nuttall

open Complex Set

/-- Under the usual analytic continuation, centered xi and zeta
have the same zeros in the open critical strip. -/
theorem riemannXiRegularized_eq_zero_iff_riemannZeta
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    riemannXiRegularized s = 0 ↔ riemannZeta s = 0 := by
  have hs₀ : s ≠ 0 := by
    intro hs
    rw [hs,Complex.zero_re] at h₀
    exact (lt_irrefl 0 h₀)
  have hs₁ : s ≠ 1 := by
    intro hs
    rw [hs,Complex.one_re] at h₁
    exact (lt_irrefl 1 h₁)
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h₀
  have hc : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs₀,div_mul_cancel₀ _ hg]
  rw [riemannXiRegularized_eq_completed s hs₀ hs₁,hc]
  constructor
  · intro hx
    by_contra hz
    exact (div_ne_zero (mul_ne_zero (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁))
      (mul_ne_zero hz hg)) (by norm_num)) hx
  · intro hz
    simp [hz]

/-- The squared-variable xi series vanishes at the squares of the
centered nontrivial zeros in the strip. -/
theorem xiIntegralSquaredSeries_eq_zero_iff_riemannZeta
    {s : ℂ} (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    xiIntegralSquaredSeries.sum ((s-1/2)^2)=0 ↔ riemannZeta s=0 := by
  rw [xiIntegralSquaredSeries_eq_centered,show (1/2:ℂ)+(s-1/2)=s by ring]
  exact riemannXiRegularized_eq_zero_iff_riemannZeta h₀ h₁

/-- Points, rather than a list with multiplicity, at which zeta vanishes
in the upper half of the open critical strip. -/
noncomputable def riemannUpperStripZeros : Set ℂ :=
  {s | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ riemannZeta s = 0}

/-- Every bounded height section of the upper-strip zero set is finite.
This assertion is about distinct points; attaching multiplicities and
choosing the globally ordered enumeration are separate steps. -/
theorem finite_riemannUpperStripZeros_below (V : ℝ) :
    ({s ∈ riemannUpperStripZeros | s.im ≤ V} : Set ℂ).Finite := by
  apply ((isCompact_closedBall (0:ℂ) (V+1)).inter_riemannZetaZeros_finite).subset
  intro s hs
  obtain ⟨⟨hre₀,hre₁,him,hz⟩,hheight⟩ := hs
  constructor
  · change dist s 0 ≤ V+1
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg hre₀.le,abs_of_nonneg him.le]
    linarith only [hre₁,hheight]
  · exact mem_riemannZetaZeros.mpr hz

#print axioms riemannXiRegularized_eq_zero_iff_riemannZeta
#print axioms xiIntegralSquaredSeries_eq_zero_iff_riemannZeta
#print axioms finite_riemannUpperStripZeros_below

end Nuttall
