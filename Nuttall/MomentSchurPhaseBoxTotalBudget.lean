import Nuttall.MomentSchurPhaseBoxLaw
import Nuttall.MomentSchurPhasePairMomentBudget
import Mathlib.Tactic.Linarith

namespace Nuttall

open scoped BigOperators

/-- Bound the finite-box sum of independent, optionally selected,
geometric coordinates by the full-law moment budget. The omitted
coordinates contribute exactly zero, also in the variance budget. -/
theorem phaseBox_total_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (q : ι → ℝ) (K : ℕ)
    (hq₀ : ∀ i, 0≤q i) (hq₁ : ∀ i, q i<1)
    {x s : ℝ} (hx : 0≤x) (hs : 0<s) (hs₁ : s≤1)
    (hmean : (∑ i∈T, q i/(1-q i))≤2*x/s)
    (hvar : (∑ i∈T, q i/(1-q i)^2)≤2*x/s^2) :
    let p (i : ι) := @phaseBoxGeometricLaw (q i) K
    let Z (u : ι → Fin (K+1)) : ℝ := ∑ i∈T, ((u i).val:ℝ)
    (∑ u, phaseProductWeight p u*(Z u^2+2*Z u)) ≤ (4*x^2+6*x)/s^2 := by
  dsimp only
  let p (i : ι) := @phaseBoxGeometricLaw (q i) K
  let f (i : ι) (u : Fin (K+1)) : ℝ := if i∈T then u.val else 0
  let a (i : ι) := if i∈T then q i/(1-q i) else 0
  let v (i : ι) := if i∈T then q i/(1-q i)^2 else 0
  have hp (i : ι) : ∑ k, p i k=1 := phaseBoxGeometricLaw_total (hq₀ i) K
  have hp₀ (i : ι) (k : Fin (K+1)) : 0≤p i k := phaseBoxGeometricLaw_nonneg (hq₀ i) k
  have hf₀ (i : ι) (k : Fin (K+1)) : 0≤f i k := by
    by_cases h : i∈T <;> simp [f,h]
  have ha (i : ι) : (∑ k, p i k * f i k) ≤ a i := by
    by_cases h : i∈T
    · simpa only [f,a,if_pos h] using (phaseBoxGeometricLaw_moments (hq₀ i) (hq₁ i) K).1
    · simp [f,a,h]
  have hv (i : ι) : (∑ k, p i k * (f i k)^2) ≤ (a i)^2+v i := by
    by_cases h : i∈T
    · simpa only [f,a,v,if_pos h] using (phaseBoxGeometricLaw_moments (hq₀ i) (hq₁ i) K).2
    · simp [f,a,v,h]
  have sT (u : ι→Fin (K+1)) : (∑ i, f i (u i))=∑ i∈T, ((u i).val:ℝ) := by
    unfold f
    rw [← Finset.sum_filter]
    simp
  have aT : (∑ i, a i)=∑ i∈T, q i/(1-q i) := by
    unfold a
    rw [← Finset.sum_filter]
    simp
  have vT : (∑ i, v i)=∑ i∈T, q i/(1-q i)^2 := by
    unfold v
    rw [← Finset.sum_filter]
    simp
  have H := phaseProductWeight_sum_le p hp f a ha
  have H' := phaseProductWeight_sq_sum_le p hp f hp₀ hf₀ a v ha hv
  simp_rw [sT] at H H'
  have ha₀ : 0≤∑ i, a i := by
    rw [aT]
    exact Finset.sum_nonneg fun i _ => div_nonneg (hq₀ i) (sub_nonneg.mpr (hq₁ i).le)
  have HB := schurPhase_pairMoment_budget (mean:=∑ i, a i) (variance:=∑ i, v i)
      hx hs hs₁ ha₀ (aT.symm ▸ hmean) (vT.symm ▸ hvar)
  simp_rw [mul_add,mul_left_comm _ (2:ℝ)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [H,H',HB]

#print axioms phaseBox_total_budget

end Nuttall
