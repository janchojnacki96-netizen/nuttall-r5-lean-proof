import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

namespace Nuttall

open MeasureTheory Set
open scoped BigOperators

noncomputable def phaseFiniteCountLT {ι : Type*} (P : Finset ι) (γ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ P, if γ i<t then 1 else 0

/-- Finite Stieltjes summation by parts for the second ordinate
moment, proved by integrating each jump's indicator. Using the
strict count changes no integral and requires no spacing premise. -/
theorem phaseFiniteCount_secondMoment {ι : Type*} (P : Finset ι)
    (γ : ι → ℝ) {U : ℝ} (hU : 0≤U) (hγ : ∀ i∈P, 0≤γ i ∧ γ i≤U) :
    (∑ i∈P, (γ i)^2) =
      (P.card:ℝ)*U^2 - ∫ t in (0:ℝ)..U, 2*t*phaseFiniteCountLT P γ t := by
  classical
  let f (t : ℝ) := 2*t
  let F (i : ι) : ℝ → ℝ := (Ioi (γ i)).indicator f
  have H (t : ℝ) : 2*t*phaseFiniteCountLT P γ t = ∑ i∈P, F i t := by
    unfold phaseFiniteCountLT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : γ i<t <;> simp [F, f, h, Set.indicator_of_mem, Set.indicator_of_notMem]
  have hf : Continuous f := continuous_const.mul continuous_id
  have hInt : IntegrableOn f (Ioc (0:ℝ) U) volume :=
    (hf.intervalIntegrable (0:ℝ) U).1
  have hFi (i : ι) : Integrable (F i) (volume.restrict (Ioc (0:ℝ) U)) :=
    hInt.indicator measurableSet_Ioi
  have hCut (i : ι) (hi : i∈P) :
      ∫ t in Ioc (0:ℝ) U, F i t = U^2-(γ i)^2 := by
    have hγ₀ := (hγ i hi).1
    have hγU := (hγ i hi).2
    have hSet : Ioc (0:ℝ) U ∩ Ioi (γ i) = Ioc (γ i) U := by
      ext t
      simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨hγ₀.trans_lt h.1,h.2⟩,h.1⟩
    rw [show F i=(Ioi (γ i)).indicator f from rfl, setIntegral_indicator measurableSet_Ioi,
      hSet, ← intervalIntegral.integral_of_le hγU]
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [H]
  rw [intervalIntegral.integral_of_le hU, integral_finsetSum _ (fun i _ => hFi i)]
  rw [Finset.sum_congr rfl hCut, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, sub_sub_cancel]

#print axioms phaseFiniteCount_secondMoment

end Nuttall
