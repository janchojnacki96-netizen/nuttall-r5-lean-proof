import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI.Airy

open Filter
open scoped Topology

noncomputable section

/-- At zero, only the first derivative of the
identity function contributes to Leibniz's formula. -/
theorem iteratedDeriv_id_mul_at_zero
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (n : ℕ) :
    iteratedDeriv (n + 1)
        (fun z : ℂ => z * f z) 0 =
      ((n + 1 : ℕ) : ℂ) *
        iteratedDeriv n f 0 := by

  have h :=
    iteratedDeriv_mul
      (n := n + 1)
      (x := (0 : ℂ))
      (f := fun z : ℂ => z)
      (g := f)
      contDiff_id.contDiffAt
      hf.contDiff.contDiffAt

  change
    iteratedDeriv (n + 1)
      (fun z : ℂ => z * f z) 0 = _ at h

  rw [h]
  simp only [iteratedDeriv_fun_id_zero]

  have hmem :
      (1 : ℕ) ∈ Finset.range (n + 1 + 1) :=
    Finset.mem_range.mpr
      (Nat.succ_lt_succ (Nat.zero_lt_succ n))

  rw [Finset.sum_eq_single_of_mem 1 hmem
    (fun j _ hj => by simp [hj])]

  simp [Nat.choose_one_right]

/-- The Airy ODE gives a three-step recurrence
for derivatives at the origin. -/
theorem airy_iteratedDeriv_recurrence
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (n : ℕ) :
    iteratedDeriv (n + 3) f 0 =
      ((n + 1 : ℕ) : ℂ) *
        iteratedDeriv n f 0 := by

  have hdd :
      deriv (deriv f) =
        fun z : ℂ => z * f z :=
    funext hode

  change
    iteratedDeriv (n + 1 + 1 + 1) f 0 = _

  rw [iteratedDeriv_succ',
      iteratedDeriv_succ', hdd]

  exact iteratedDeriv_id_mul_at_zero f hf n

/-- Zero initial values force every Taylor
coefficient to vanish. -/
theorem airy_all_derivatives_zero
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (h0 : f 0 = 0)
    (h1 : deriv f 0 = 0)
    (n : ℕ) :
    iteratedDeriv n f 0 = 0 := by

  have h2 : iteratedDeriv 2 f 0 = 0 := by
    change iteratedDeriv (1 + 1) f 0 = 0
    rw [iteratedDeriv_succ',
        iteratedDeriv_one, hode, zero_mul]

  have htriple (j : ℕ) :
      iteratedDeriv j f 0 = 0 ∧
      iteratedDeriv (j + 1) f 0 = 0 ∧
      iteratedDeriv (j + 2) f 0 = 0 := by

    induction j with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simpa only [iteratedDeriv_zero] using h0
      · simpa only [
          Nat.zero_add, iteratedDeriv_one] using h1
      · simpa only [Nat.zero_add] using h2

    | succ j ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      change iteratedDeriv (j + 3) f 0 = 0
      rw [airy_iteratedDeriv_recurrence
            f hf hode j,
          ih.1, mul_zero]

  exact (htriple n).1

/-- Exact specification of uniqueness among
entire solutions of the Airy ODE. -/
def AiryZeroInitialUniqueness : Prop :=
  ∀ f : ℂ → ℂ,
    Differentiable ℂ f →
    (∀ z, deriv (deriv f) z = z * f z) →
    f 0 = 0 →
    deriv f 0 = 0 →
    ∀ z, f z = 0

/-- Entire Airy solutions with zero initial
values vanish identically on ℂ. -/
theorem airy_zero_initial_uniqueness :
    AiryZeroInitialUniqueness := by

  intro f hf hode h0 h1

  have hall (n : ℕ) :
      iteratedDeriv n f 0 = 0 :=
    airy_all_derivatives_zero
      f hf hode h0 h1 n

  -- Every scalar Taylor coefficient is zero.
  have hc :
      (fun n : ℕ =>
        iteratedDeriv n f (0 : ℂ) /
          (n.factorial : ℂ)) =
        (0 : ℕ → ℂ) := by
    funext n
    change
      iteratedDeriv n f 0 /
        (n.factorial : ℂ) = 0
    rw [hall n, zero_div]

  -- Complex differentiability gives analyticity.
  have hp :
      HasFPowerSeriesAt f
        (0 : FormalMultilinearSeries ℂ ℂ ℂ)
        0 := by
    have H :=
      (hf.analyticAt (0 : ℂ)).hasFPowerSeriesAt

    rw [hc,
      FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at H

    exact H

  -- The function therefore vanishes near zero.
  have he :
      f =ᶠ[𝓝 (0 : ℂ)] (0 : ℂ → ℂ) :=
    hp.eventually_eq_zero

  have ha :
      AnalyticOnNhd ℂ f Set.univ :=
    fun z _ => hf.analyticAt z

  have hb :
      AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ :=
    fun z _ =>
      (differentiable_zero :
        Differentiable ℂ (0 : ℂ → ℂ)).analyticAt z

  -- Identity theorem on the connected plane.
  have hfun : f = (0 : ℂ → ℂ) :=
    AnalyticOnNhd.eq_of_eventuallyEq ha hb he

  intro z
  exact congrFun hfun z

end

end Nuttall.DeficitI.Airy

