import Nuttall.SectorEntireQuotient
import Nuttall.SectorZeroFreeSublinear

namespace Nuttall

open Complex MeromorphicAt

/-- Entire normalized functions with matching finite local orders
are equal once their quotient has a sublinear logarithmic bound on
arbitrarily large circles that avoid the denominator zeros. -/
theorem eq_of_normalized_entire_equal_orders_ratio_bound
    {f p : ℂ → ℂ} (hf : Differentiable ℂ f) (hp : Differentiable ℂ p)
    (hf₀ : f 0=1) (hp₀ : p 0=1)
    (hOrd : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt p z)
    (hFin : ∀ z, meromorphicOrderAt p z≠⊤)
    (hGrowth : ∀ ε : ℝ, 0<ε → ∀ T : ℝ, ∃ R>T,
      ∀ z : ℂ, ‖z‖=R → p z≠0 ∧ ‖f z/p z‖≤Real.exp (ε*R)) :
    f=p := by
  obtain ⟨q,hqD,hqNZ,hqEq⟩ :=
    exists_zero_free_entire_quotient_of_equal_orders hf hp hOrd hFin
  have hp₀' : p 0≠0 := by rw [hp₀]; norm_num
  have hq₀ : q 0=1 := by rw [hqEq 0 hp₀',hf₀,hp₀,div_one]
  have hqB (ε : ℝ) (hε : 0<ε) (T : ℝ) :
      ∃ R>T, ∀ z : ℂ, ‖z‖=R → ‖q z/q 0‖≤Real.exp (ε*R) := by
    obtain ⟨R,hR,hF⟩ := hGrowth ε hε T
    refine ⟨R,hR,?_⟩
    intro z hz
    obtain ⟨hpz,hbound⟩ := hF z hz
    rw [hq₀,div_one,hqEq z hpz]
    exact hbound
  have hQ := entire_eq_const_of_zero_free_sublinear_log_on_circles hqD hqNZ hqB
  funext z
  by_cases hpz : p z=0
  · rw [hpz]
    by_contra hfz
    have H := (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz
    rw [hOrd z] at H
    exact ((hp.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp H) hpz
  · have H := hqEq z hpz
    rw [hQ z,hq₀] at H
    simpa only [one_mul] using (div_eq_iff hpz).mp H.symm

#print axioms eq_of_normalized_entire_equal_orders_ratio_bound

end Nuttall
