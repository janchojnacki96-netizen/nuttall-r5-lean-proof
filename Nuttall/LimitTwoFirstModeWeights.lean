import Nuttall.LimitTwoDiscreteTilt
import Mathlib.Data.Nat.Choose.Basic

/-! Actual finite weights of the positive gamma part from §5.
The manuscript's L=n+1. The factor exp(-u), independent of k,
is omitted from the weights. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

noncomputable def firstModeWeight (n k : ℕ) (u : ℝ) (j : Fin (n+1)) : ℝ :=
  (n.choose j.val : ℝ) * u^j.val * ((n+k-j.val).factorial : ℝ) /
    ((n+k).factorial : ℝ)
noncomputable def firstModeWeightTotal (n k : ℕ) (u : ℝ) : ℝ :=
  ∑ j : Fin (n+1), firstModeWeight n k u j

noncomputable def firstModeWeightProb (n k : ℕ) (u : ℝ) (j : Fin (n+1)) : ℝ :=
  firstModeWeight n k u j / firstModeWeightTotal n k u

theorem firstModeWeight_nonneg (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) (j : Fin (n+1)) :
    0 ≤ firstModeWeight n k u j := by unfold firstModeWeight; positivity

theorem firstModeWeightTotal_pos (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < firstModeWeightTotal n k u := by
  unfold firstModeWeightTotal
  apply Finset.sum_pos' (fun j _ => firstModeWeight_nonneg n k hu j)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  have E : ((n+k).factorial : ℝ) ≠ 0 := by positivity
  simp [firstModeWeight, E]

theorem firstModeWeightProb_sum (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j, firstModeWeightProb n k u j = 1 := by
  unfold firstModeWeightProb
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (firstModeWeightTotal_pos n k hu).ne'

noncomputable def firstModeBirthRate (n k : ℕ) (u : ℝ) (j : Fin (n+1)) : ℝ :=
  u * ((n:ℝ)-j.val) / ((n:ℝ)+k-j.val)

private theorem birthRate_le (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) (j : Fin (n+1)) :
    firstModeBirthRate n k u j ≤ u := by
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  unfold firstModeBirthRate
  by_cases hk : (n:ℝ)+k-j.val = 0
  · simpa [hk] using hu
  · apply (div_le_iff₀ (lt_of_le_of_ne (by linarith : 0 ≤ (n:ℝ)+k-j.val) (Ne.symm hk))).mpr
    nlinarith only [mul_nonneg hu (Nat.cast_nonneg k)]

private theorem birthRate_antitone (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Antitone (firstModeBirthRate n k u) := by
  intro i j hij
  have H : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
  have hi := H.trans hj
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  unfold firstModeBirthRate
  by_cases hz : (n:ℝ)+k-j.val = 0
  · rw [hz, div_zero]
    exact div_nonneg (mul_nonneg hu (by linarith)) (by linarith)
  · apply (div_le_div_iff₀ (lt_of_le_of_ne (by linarith : 0 ≤ (n:ℝ)+k-j.val) (Ne.symm hz))
      (show 0 < (n:ℝ)+k-i.val by
        have hp : 0 < (n:ℝ)+k-j.val := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        linarith)).mpr
    nlinarith only [mul_nonneg hu (mul_nonneg hk (sub_nonneg.mpr H))]

/-- Neighboring j-weights obey detailed balance without dividing by
a weight (so u=0 is included). -/
theorem firstModeWeight_detailed_balance (n k : ℕ) (u : ℝ) (j : Fin n) :
    firstModeWeight n k u j.succ * (j.val+1 : ℝ) =
      firstModeWeight n k u j.castSucc * firstModeBirthRate n k u j.castSucc := by
  have hj := j.isLt
  have hc : (n.choose (j.val+1):ℝ)*(j.val+1) = (n.choose j.val:ℝ)*(n-j.val) := by
    have H := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n j.val)
    push_cast [Nat.cast_sub (show j.val ≤ n by omega)] at H
    exact H
  have hn : (0:ℝ) < (n:ℝ)+k-j.val := by
    have h : (j.val:ℝ) < n := by exact_mod_cast hj
    linarith
  have hD : ((n+k).factorial : ℝ) ≠ 0 := by positivity
  let K : ℝ := ((n+k-(j.val+1)).factorial : ℝ)
  let G : ℝ := ((n+k).factorial : ℝ)
  have hfac : ((n+k-j.val).factorial : ℝ) = ((n:ℝ)+k-j.val)*K := by
    conv_lhs => rw [show n+k-j.val = (n+k-(j.val+1))+1 by omega, Nat.factorial_succ]
    push_cast [Nat.cast_sub (show j.val+1 ≤ n+k by omega)]
    dsimp [K]
    ring
  simp only [firstModeWeight, firstModeBirthRate, Fin.val_succ, Fin.val_castSucc, pow_succ]
  rw [hfac]
  change ((n.choose (j.val+1):ℝ)*(u^j.val*u)*K/G)*(j.val+1) =
    ((n.choose j.val:ℝ)*u^j.val*(((n:ℝ)+k-j.val)*K)/G)*(u*((n:ℝ)-j.val)/((n:ℝ)+k-j.val))
  calc
    _ = ((n.choose (j.val+1):ℝ)*(j.val+1))*(u^j.val*u)*K/G := by ring
    _ = _ := by rw [hc]; field_simp [hn.ne', show G ≠ 0 from hD]

theorem firstModeWeight_mean_variance_le (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    finiteMean (firstModeWeightProb n k u) (fun j => (j.val:ℝ)) ≤ u ∧
      finiteVariance (firstModeWeightProb n k u) (fun j => (j.val:ℝ)) ≤ u := by
  apply finite_index_mean_variance_le _ (firstModeBirthRate n k u) u
    (fun j => div_nonneg (firstModeWeight_nonneg n k hu j) (firstModeWeightTotal_pos n k hu).le)
    (firstModeWeightProb_sum n k hu) (birthRate_le n k hu) (birthRate_antitone n k hu)
  · simp [firstModeBirthRate]
  · intro j
    have E := firstModeWeight_detailed_balance n k u j
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, E]

theorem firstModeWeight_next (n k : ℕ) (u : ℝ) (j : Fin (n+1)) :
    firstModeWeight n (k+1) u j = firstModeWeight n k u j *
      (((n:ℝ)+k+1-j.val)/((n:ℝ)+k+1)) := by
  have hj := j.isLt
  have hD : ((n+k).factorial : ℝ) ≠ 0 := by positivity
  have hs : (0:ℝ) < (n:ℝ)+k+1 := by positivity
  unfold firstModeWeight
  rw [show n+(k+1)-j.val = (n+k-j.val)+1 by omega,
    show n+(k+1) = (n+k)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast [Nat.cast_sub (show j.val ≤ n+k by omega)]
  field_simp [hD, hs.ne']
  ring

#print axioms firstModeWeight_detailed_balance
#print axioms firstModeWeight_mean_variance_le
#print axioms firstModeWeight_next
end Nuttall.LimitTwo
