import Nuttall.MomentSchurPhaseFiniteCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Nuttall

open MeasureTheory Set
open scoped BigOperators

/-- Finite partial summation for a differentiable test of the zero
height. For inverse powers, the integrand is the positive layer
weight; the right-end boundary term is retained explicitly. -/
theorem phaseFiniteCount_partialSum {ι : Type*} (P : Finset ι)
    (γ : ι → ℝ) {T V : ℝ} (hTV : T≤V)
    (hγ : ∀ i∈P, T≤γ i ∧ γ i≤V) (F g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc T V))
    (hF : ∀ s∈Icc T V, HasDerivAt F (-g s) s) :
    (∑ i∈P, F (γ i)) =
      (P.card:ℝ)*F V + ∫ s in T..V, g s*phaseFiniteCountLT P γ s := by
  classical
  let G (i : ι) : ℝ → ℝ := (Ioi (γ i)).indicator g
  have H (s : ℝ) : g s*phaseFiniteCountLT P γ s = ∑ i∈P, G i s := by
    unfold phaseFiniteCountLT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : γ i<s <;> simp [G,h,Set.indicator_of_mem,Set.indicator_of_notMem]
  have hg' : IntervalIntegrable g volume T V := ContinuousOn.intervalIntegrable (by
    rwa [uIcc_of_le hTV])
  have hGi (i : ι) : Integrable (G i) (volume.restrict (Ioc T V)) :=
    hg'.1.indicator measurableSet_Ioi
  have hCut (i : ι) (hi : i∈P) :
      ∫ s in Ioc T V, G i s = F (γ i)-F V := by
    obtain ⟨hl,hu⟩ := hγ i hi
    have hSet : Ioc T V ∩ Ioi (γ i) = Ioc (γ i) V := by
      ext s
      simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hl.trans_lt h.1,h.2⟩,h.1⟩⟩
    rw [show G i = (Ioi (γ i)).indicator g from rfl, setIntegral_indicator measurableSet_Ioi,
      hSet,← intervalIntegral.integral_of_le hu]
    have hg'' : IntervalIntegrable (fun s => -g s) volume (γ i) V :=
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hu]
        exact hg.mono (Icc_subset_Icc_left hl))).neg
    have J := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=F) (fun s hs => hF s (Icc_subset_Icc_left hl (by rwa [← uIcc_of_le hu]))) hg''
    rw [intervalIntegral.integral_neg] at J
    linarith only [J]
  simp_rw [H]
  rw [intervalIntegral.integral_of_le hTV, integral_finsetSum _ (fun i _ => hGi i),
    Finset.sum_congr rfl hCut,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms phaseFiniteCount_partialSum

end Nuttall
