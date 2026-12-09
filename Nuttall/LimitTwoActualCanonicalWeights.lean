import Nuttall.LimitTwoCanonicalWeightFormula
import Nuttall.LimitTwoShiftWeightedBudget
import Nuttall.ShiftedMomentRegularity

/-! The quantitative canonical weights of the actual full and
first-mode polynomial-shift families. This still does not identify
arbitrary selected determinants with iterated integrals. -/

namespace Nuttall.LimitTwo

open Filter
open scoped BigOperators ContDiff Topology

/-- Zero-based leading canonical weight at a given depth. -/
noncomputable def canonicalWeight (f : ℕ → ℝ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (canonicalReduce^[i] f) 0 u

theorem canonicalWeight_pos_of_finitePrefix {n i : ℕ} (f : ℕ → ℝ → ℝ) (u : ℝ)
    (hi : i < n) (hf : ∀ j < n, ContDiffAt ℝ ((n-1:ℕ):ℕ∞ω) (f j) u)
    (hW : ∀ k ≤ n, 0 < canonicalPrefix f k u) : 0 < canonicalWeight f i u := by
  unfold canonicalWeight
  rw [canonicalLeading_eq_prefix_quotient_of_finiteJet i n f u hi hf hW]
  split_ifs
  · exact hW 1 (by omega)
  · exact div_pos (mul_pos (hW _ (by omega)) (hW _ (by omega))) (pow_pos (hW _ (by omega)) _)

private theorem canonicalWeight_pos_of_prefix {n i : ℕ} (f : ℕ → ℝ → ℝ) (u : ℝ)
    (hi : i < n) (hf : ∀ j < n, ContDiffAt ℝ ∞ (f j) u)
    (hW : ∀ k ≤ n, 0 < canonicalPrefix f k u) : 0 < canonicalWeight f i u :=
  canonicalWeight_pos_of_finitePrefix f u hi (fun j hj => (hf j hj).of_le (by simp)) hW

theorem full_prefix_shiftedMoment {L k : ℕ} (hL : 1 ≤ L) (u : ℝ) :
    canonicalPrefix (fun j => shiftedMoment (L-1+j)) k u = shiftedMomentWronskian L k u := by
  unfold canonicalPrefix familyWronskian shiftedMomentWronskian
  congr 1
  ext i j
  have h : L-1+j.val = L+j.val-1 := by omega
  simp only [Matrix.of_apply, h]

theorem model_prefix_tailMomentWeight {L k : ℕ} (hL : 1 ≤ L) (u : ℝ) :
    canonicalPrefix (fun j => tailMomentWeight (L-1+j)) k u = modelTailWeightWronskian L k u := by
  unfold canonicalPrefix familyWronskian modelTailWeightWronskian
  congr 1
  ext i j
  have h : L-1+j.val = L+j.val-1 := by omega
  simp only [Matrix.of_apply, h]

/-- At every regular node on the common cube the genuine leading
weights are positive, and have a shared absolute logarithmic
budget, independent of the evaluation node of each integration level. -/
theorem eventually_actualCanonicalWeights_budget :
    ∀ᶠ r : ℕ in atTop, ∀ p L : ℕ, p ≤ r → r ≤ L →
      ∃ V : ℕ → ℝ, (∀ i, 0 ≤ V i) ∧
        (∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ)*V i) ≤ 104000 ∧
        ∀ i < p, ∀ u : ℝ, 0 < u → u ≤ shiftCriticalCutoff r →
          (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) →
          let S := canonicalWeight (fun j => shiftedMoment (L-1+j)) i u
          let M := canonicalWeight (fun j => tailMomentWeight (L-1+j)) i u
          0 < S ∧ 0 < M ∧ |Real.log S-Real.log M| ≤ V i := by
  filter_upwards [eventually_weighted_fullTheta_prefix_logWronskians_le,
    eventually_fullModel_prefix_pos, eventually_ge_atTop (2:ℕ)] with r hU hPos hr p L hp hL
  obtain ⟨U, hU₀, hUs, hUu⟩ := hU p L hp hL
  let V (i : ℕ) := U i+(if 1 ≤ i then 2*U (i-1) else 0)+(if 2 ≤ i then U (i-2) else 0)
  have hV₀ (i : ℕ) : 0 ≤ V i := by
    dsimp [V]
    have h₀ := hU₀ i
    have h₁ := hU₀ (i-1)
    have h₂ := hU₀ (i-2)
    split_ifs <;> positivity
  have hUs' := canonicalWeight_weighted_logBudget_le p U hU₀
  refine ⟨V, hV₀, hUs'.trans (by linarith), ?_⟩
  intro i hi u hu huB hKn
  let f := fun j => shiftedMoment (L-1+j)
  let g := fun j => tailMomentWeight (L-1+j)
  have hL₁ : 1 ≤ L := by omega
  have hf (j : ℕ) (_ : j < p) : ContDiffAt ℝ ∞ (f j) u :=
    contDiffAt_shiftedMoment_off_knots _ hKn
  have hg (j : ℕ) (_ : j < p) : ContDiffAt ℝ ∞ (g j) u := by
    unfold g tailMomentWeight
    fun_prop
  have hF (k : ℕ) (hk : k ≤ p) : 0 < canonicalPrefix f k u := by
    by_cases h : k = 0
    · simp [h]
    · rw [full_prefix_shiftedMoment hL₁]
      exact (hPos L k hL (by omega) (hk.trans hp) u hu huB).2 (Or.inr hKn)
  have hG (k : ℕ) (hk : k ≤ p) : 0 < canonicalPrefix g k u := by
    by_cases h : k = 0
    · simp [h]
    · rw [model_prefix_tailMomentWeight hL₁]
      exact (hPos L k hL (by omega) (hk.trans hp) u hu huB).1
  have hU' (i : ℕ) (hi : i < p) :
      |Real.log (canonicalPrefix f (i+1) u)-Real.log (canonicalPrefix g (i+1) u)| ≤ U i := by
    rw [full_prefix_shiftedMoment hL₁, model_prefix_tailMomentWeight hL₁]
    exact hUu i hi u hu huB hKn
  exact ⟨canonicalWeight_pos_of_prefix f u hi hf hF, canonicalWeight_pos_of_prefix g u hi hg hG,
    canonicalLeading_log_diff_le_of_prefix f g u hi hf hg hF hG U hU'⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_actualCanonicalWeights_budget
