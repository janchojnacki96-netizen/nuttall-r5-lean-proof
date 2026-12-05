import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace Nuttall

open Filter Set
open scoped Topology

/-- On an open set, locally uniform convergence of holomorphic functions
also gives locally uniform convergence at each finite derivative order. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv_complex
    {ι : Type*} {l : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv j (F i)) (iteratedDeriv j f) l U := by
  have ha (k : ℕ) (i : ι) (z : ℂ) (hz : z ∈ U) :
      AnalyticAt ℂ (iteratedDeriv k (F i)) z := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hF i z hz
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall fun i z hz =>
        (ha j i z hz).differentiableAt.differentiableWithinAt) hU

/-- A scalar coefficient is the normalized iterated derivative. -/
theorem complex_series_coeff_eq_iteratedDeriv {f : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z) (j : ℕ) :
    a j = (↑j.factorial : ℂ)⁻¹ * iteratedDeriv j f z := by
  obtain ⟨r, hr⟩ := h
  have hs := hr.factorial_smul (1 : ℂ) j
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hs
  rw [← hs, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr j.factorial_ne_zero), one_mul]

/-- Locally uniform convergence transfers the exact scalar coefficients of
holomorphic approximants to the scalar coefficients of the limit. -/
theorem tendsto_complex_series_coeff_of_locallyUniformlyOn
    {ι : Type*} {l : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ}
    {A : ι → ℕ → ℂ} {a : ℕ → ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U)
    (hA : ∀ i, HasFPowerSeriesAt (F i) (FormalMultilinearSeries.ofScalars ℂ (A i)) z)
    (ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z) (j : ℕ) :
    Tendsto (fun i => A i j) l (𝓝 (a j)) := by
  have hd := (tendstoLocallyUniformlyOn_iteratedDeriv_complex hU hF h j).tendsto_at hz
  simpa only [complex_series_coeff_eq_iteratedDeriv (hA _) j,
    complex_series_coeff_eq_iteratedDeriv ha j] using
    (tendsto_const_nhds (x := (↑j.factorial : ℂ)⁻¹)).mul hd

#print axioms tendstoLocallyUniformlyOn_iteratedDeriv_complex
#print axioms complex_series_coeff_eq_iteratedDeriv
#print axioms tendsto_complex_series_coeff_of_locallyUniformlyOn

end Nuttall
